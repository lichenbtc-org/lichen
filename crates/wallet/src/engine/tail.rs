//! BABE's tail of a dispute, the user's side: after the L2's front, the
//! hub must assert before the front's last window ends, or that link's
//! terminal pays her claim. Its proof she checks natively: a valid one she
//! lets stand (`success` pays out); a false one she challenges, revealing
//! π1's input secrets by completing the hub's adaptor pre-signatures with
//! her dealing's, and if the hub can't answer with a kept instance's
//! `msg` within `Δ1`, `failure` pays her claim.

use std::io::Read;
use std::time::Duration;

use anyhow::{bail, ensure, Context, Result};
use bitcoin::OutPoint;
use lichen_babe::graph::Graph;
use lichen_babe::reveal::{complete, reveal_args};
use lichen_btc::adaptor::AdaptorSig;
use lichen_chain::{Chain, Net, Stall};
use lichen_proto::hp::Disputed;
use lichen_proto::{ProofParts, ProofRequest, Statement};

use super::{confirmed_at, revealed, wait_link, Engine, Next, Outcome};

/// The most bytes the hub's answer to `/hp/proof` may take: π2 and π3,
/// hex in JSON, are some 220.
const PARTS_CAP: u64 = 64 * 1024;

/// How long one ask for π2 and π3 may take, from connecting to the
/// answer's last byte. Not [`lichen_proto::http::quick`]'s bound, which
/// is on silence: the hub, which wins if she runs out of Δ2, could answer
/// a byte at a time for ever. Short on regtest, whose Δ2 is seconds.
fn ask_deadline(net: Net) -> Duration {
    match net {
        Net::Regtest => Duration::from_secs(1),
        Net::Mutinynet | Net::Signet | Net::Testnet4 => Duration::from_secs(30),
    }
}

/// One ask for π2 and π3 (`POST url` with `body`): the answer read whole
/// within `deadline`, and refused past `cap` bytes, whatever the hub does
/// with it.
fn ask_parts(url: &str, body: &str, deadline: Duration, cap: u64) -> Result<ProofParts> {
    match lichen_proto::http::quick().post(url).timeout(deadline).set("Content-Type", "application/json").send_string(body) {
        Ok(r) => Ok(serde_json::from_slice(&read_capped(r, cap)?)?),
        Err(ureq::Error::Status(code, r)) => {
            let v: serde_json::Value = read_capped(r, cap).ok().and_then(|b| serde_json::from_slice(&b).ok()).unwrap_or_default();
            bail!("the hub refused ({code}): {}", v.get("error").and_then(|e| e.as_str()).unwrap_or("?"))
        }
        Err(e) => bail!("{url}: {e}"),
    }
}

/// A response's body, if it is at most `cap` bytes.
fn read_capped(r: ureq::Response, cap: u64) -> Result<Vec<u8>> {
    let mut b = vec![];
    r.into_reader().take(cap + 1).read_to_end(&mut b)?;
    ensure!(b.len() as u64 <= cap, "an answer of over {cap} bytes");
    Ok(b)
}

/// `ask` until it answers or, after a failure, the chain (`height`) is at
/// `until`: once at least, then again after `wait`, doubling up to a
/// minute. None by `until`.
fn ask_until<T>(mut ask: impl FnMut() -> Result<T>, mut height: impl FnMut() -> Result<u32>, until: u32, net: Net, mut wait: Duration, say: impl Fn(String)) -> Result<Option<T>> {
    let mut stall = Stall::new(height()?, net);
    let mut said = false;
    loop {
        let e = match ask() {
            Ok(t) => return Ok(Some(t)),
            Err(e) => e,
        };
        let h = height()?;
        if h >= until {
            say(format!("the hub didn't hand over the rest of its proof by block {until}: {e:#}"));
            return Ok(None);
        }
        if !said {
            say(format!("the hub didn't hand over the rest of its proof ({e:#}): asking again until block {until}"));
            said = true;
        }
        ensure!(!stall.stalled(h), "the chain stalled");
        std::thread::sleep(wait);
        wait = (wait * 2).min(Duration::from_secs(60));
    }
}

impl Engine<'_> {
    /// π2 and π3 of the proof the hub asserted (`POST /hp/proof`), which
    /// `assert` does not carry: asked until block `until`, since a hub may
    /// be restarting or out of reach when its assertion confirms, and a
    /// challenge it answers costs her more than the wait. Each ask has a
    /// deadline ([`ask_deadline`]) and a size cap ([`PARTS_CAP`]), so a
    /// hub dribbling or flooding its answer fails the ask as one silent
    /// would; a refusal or no answer is asked again, less often each time.
    /// Parts handed over are final, whether or not they prove (a hub that
    /// hands over false ones gains nothing by being asked again). None by
    /// `until`.
    fn proof_parts(&self, chain: &Chain, cid: u32, until: u32) -> Result<Option<ProofParts>> {
        let body = serde_json::to_string(&ProofRequest { cid })?;
        let url = format!("{}/hp/proof", self.opts.hub);
        let deadline = ask_deadline(chain.network);
        ask_until(|| ask_parts(&url, &body, deadline, PARTS_CAP), || chain.height(), until, chain.network, Duration::from_secs(1), |m| self.step(m))
    }

    /// The tail, the front's last link confirmed at `at`: if the hub's
    /// proof stands, `success` pays `b_corr` (or, with none, the hub).
    pub(crate) fn tail(&mut self, chain: &Chain, d: &Disputed, statement: &Statement, journal: &[u8], at: u32, b_corr: Option<u32>) -> Result<Outcome> {
        let last = d.last_front()?;
        let link = d.graph.front.links()?.pop().context("an empty front")?;
        let w = d.graph.tail.windows;
        self.step(format!("the hub may assert until block {}", at + u32::from(link.window)));
        let assert = match wait_link(chain, &d.txid("assert"), &OutPoint { txid: d.txid(last), vout: 0 }, at + u32::from(link.window))? {
            Next::Link(tx) => tx,
            Next::Deadline => {
                self.step(format!("the hub didn't assert: {} pays the user", link.terminal));
                let txid = self.post_terminal(chain, &d.finish(link.terminal, vec![])?, &d.set[link.terminal].prevout)?;
                return self.paid(Outcome::HubTimedOut(txid));
            }
            Next::Taken => return self.lost(d.txid(last)),
        };
        // its proof, checked natively: π1 the chain's, π2 and π3 the hub's
        let asserted = d.asserted(&assert)?;
        let kind = statement.hp_kind()?;
        let asserted_at = confirmed_at(chain, &d.txid("assert"))?.context("the assertion")?;
        // asked for during the first half of Δ2, the second left for her
        // challenge to confirm; once, if she challenges whatever it shows
        let until = if self.opts.unchecked_claims { 0 } else { asserted_at + u32::from(w.delta2) / 2 };
        let parts = self.proof_parts(chain, d.record.cid(), until)?;
        let valid = parts.is_some_and(|p| asserted.proof(&p.pi2, &p.pi3).is_some_and(|p| kind.verify(journal, &p)));
        if valid && !self.opts.unchecked_claims {
            return match b_corr {
                Some(b_corr) => {
                    self.step(format!("the hub proved the claim is owed at most {b_corr} units: success pays that from block {}", asserted_at + u32::from(w.delta2)));
                    let success = self.await_terminal(chain, d, "assert", "success", asserted_at + u32::from(w.delta2))?;
                    self.paid(Outcome::Corrected { success, b_corr })
                }
                None => {
                    self.step("the hub proved the claim false: success pays it the contract".into());
                    self.lost(d.txid("assert"))
                }
            };
        }
        self.step(format!("{}: challenging", if valid { "the hub's proof is valid, challenging anyway" } else { "the hub's proof is false" }));
        ensure!(chain.height()? < asserted_at + u32::from(w.delta2) || chain.get_tx(&d.txid("challenge_assert")).is_some(), "the challenge's window has passed");
        let keys = d.record.hp();
        let presigs: Vec<[AdaptorSig; 4]> = keys.hub_presigs.iter().map(|s| s.each_ref().map(AdaptorSig::from)).collect();
        let msg = Graph::link_sighash(std::slice::from_ref(&d.set["challenge_assert"]), "challenge_assert")?;
        let revealed = revealed(self.signer.contract(), keys.n, keys.kept.len() as u32, &kind, journal, (&keys.hub_adaptor, &msg, &presigs), &asserted.digits);
        let sigs = complete(&presigs, &asserted.digits, &revealed);
        let wire = Graph::challenge_wire(reveal_args(&asserted.preimages, &sigs));
        let tx = d.finish("challenge_assert", wire)?;
        let vsize = tx.vsize();
        let challenged = self.post_link(chain, "challenge_assert", tx)?;
        let deadline = challenged + u32::from(w.delta1);
        self.step(format!("challenged at {challenged} ({vsize} vB): the hub may answer until block {deadline}"));
        let c_op = OutPoint { txid: d.txid("challenge_assert"), vout: 0 };
        let mut stall = Stall::new(chain.height()?, chain.network);
        loop {
            if !chain.unspent(&c_op)? {
                if chain.get_tx(&d.txid("failure")).is_some() {
                    return self.paid(Outcome::Refuted(d.txid("failure")));
                }
                self.step("the hub answered the challenge: its proof was valid".into());
                return self.lost(c_op.txid);
            }
            let h = chain.height()?;
            if h >= deadline {
                let txid = self.post_terminal(chain, &d.finish("failure", vec![])?, &d.set["failure"].prevout)?;
                self.step(format!("the hub didn't answer: failure pays the user, {txid}"));
                return self.paid(Outcome::Refuted(txid));
            }
            ensure!(!stall.stalled(h), "the chain stalled");
            std::thread::sleep(Duration::from_millis(100));
        }
    }

    /// Wait for terminal `terminal` (spending `link`'s output) from block
    /// `due`, posting it herself if the hub hasn't; its txid.
    pub fn await_terminal(&self, chain: &Chain, d: &Disputed, link: &str, terminal: &str, due: u32) -> Result<bitcoin::Txid> {
        let op = OutPoint { txid: d.txid(link), vout: 0 };
        let from = confirmed_at(chain, &op.txid)?.context("the link")?;
        let mut stall = Stall::new(chain.height()?, chain.network);
        let mut posted = false;
        loop {
            if let Some(t) = chain.spender(&op, from)? {
                return Ok(t);
            }
            let h = chain.height()?;
            if h >= due + 2 && !posted && chain.unspent(&op)? {
                // the hub hasn't: hers to post
                if let Err(e) = self.post_terminal(chain, &d.finish(terminal, vec![])?, &d.set[terminal].prevout) {
                    self.step(format!("posting {terminal}: {e:#}"));
                }
                posted = true;
            }
            ensure!(!stall.stalled(h), "the chain stalled");
            std::thread::sleep(Duration::from_millis(200));
        }
    }}

#[cfg(test)]
mod tests {
    use super::*;
    use std::cell::Cell;
    use std::io::Write;
    use std::net::{TcpListener, TcpStream};
    use std::time::Instant;

    /// A hub that answers one `/hp/proof` with `answer`, once it has read
    /// the request: its URL.
    fn hub(answer: impl FnOnce(&mut TcpStream) + Send + 'static) -> String {
        let l = TcpListener::bind("127.0.0.1:0").unwrap();
        let url = format!("http://{}/hp/proof", l.local_addr().unwrap());
        std::thread::spawn(move || {
            let (mut s, _) = l.accept().unwrap();
            let mut req = vec![];
            let mut byte = [0u8];
            while !req.ends_with(b"\r\n\r\n") && s.read(&mut byte).unwrap() == 1 {
                req.push(byte[0]);
            }
            let head = String::from_utf8_lossy(&req).to_lowercase();
            let len: usize = head.lines().find_map(|l| l.strip_prefix("content-length:")).map_or(0, |v| v.trim().parse().unwrap());
            s.read_exact(&mut vec![0; len]).unwrap();
            answer(&mut s);
        });
        url
    }

    fn body() -> String {
        serde_json::to_string(&ProofRequest { cid: 7 }).unwrap()
    }

    fn parts() -> ProofParts {
        ProofParts { pi2: vec![2; 64], pi3: vec![3; 32] }
    }

    fn ok_head(len: usize) -> String {
        format!("HTTP/1.1 200 OK\r\nContent-Type: application/json\r\nContent-Length: {len}\r\n\r\n")
    }

    #[test]
    fn an_answer_is_read() {
        let json = serde_json::to_string(&parts()).unwrap();
        let url = hub(move |s| s.write_all(format!("{}{json}", ok_head(json.len())).as_bytes()).unwrap());
        let got = ask_parts(&url, &body(), Duration::from_secs(5), PARTS_CAP).unwrap();
        assert_eq!((got.pi2, got.pi3), (parts().pi2, parts().pi3));
    }

    /// The hub's stall: a byte well within every read's timeout, the
    /// answer never whole. The deadline ends the ask.
    #[test]
    fn a_dribbled_answer_fails_at_the_deadline() {
        let url = hub(|s| {
            let _ = s.write_all(format!("{}{{", ok_head(1_000_000)).as_bytes());
            for _ in 0..100 {
                std::thread::sleep(Duration::from_millis(100));
                if s.write_all(b" ").is_err() {
                    return;
                }
            }
        });
        let t = Instant::now();
        let e = ask_parts(&url, &body(), Duration::from_millis(500), PARTS_CAP).unwrap_err();
        assert!(t.elapsed() < Duration::from_secs(3), "{:?}: {e:#}", t.elapsed());
    }

    /// A hub flooding its answer: refused at the cap, not buffered.
    #[test]
    fn a_flooded_answer_fails_at_the_cap() {
        let url = hub(|s| {
            let _ = s.write_all(ok_head(1 << 30).as_bytes());
            let chunk = vec![b' '; 1 << 16];
            while s.write_all(&chunk).is_ok() {}
        });
        let e = ask_parts(&url, &body(), Duration::from_secs(10), PARTS_CAP).unwrap_err();
        assert!(format!("{e:#}").contains(&format!("over {PARTS_CAP} bytes")), "{e:#}");
    }

    #[test]
    fn a_silent_hub_fails_at_the_deadline() {
        let url = hub(|_| std::thread::sleep(Duration::from_secs(10)));
        let t = Instant::now();
        assert!(ask_parts(&url, &body(), Duration::from_millis(500), PARTS_CAP).is_err());
        assert!(t.elapsed() < Duration::from_secs(3), "{:?}", t.elapsed());
    }

    #[test]
    fn a_refusal_fails_with_its_reason() {
        let url = hub(|s| {
            let json = r#"{"error":"no such contract"}"#;
            s.write_all(format!("HTTP/1.1 400 Bad Request\r\nContent-Length: {}\r\n\r\n{json}", json.len()).as_bytes()).unwrap();
        });
        let e = ask_parts(&url, &body(), Duration::from_secs(5), PARTS_CAP).unwrap_err();
        assert!(format!("{e:#}").contains("no such contract"), "{e:#}");
    }

    /// `ask_until` over asks that fail `fails` times then answer, the
    /// chain at `heights` (the last repeated): the answer, and how many
    /// asks.
    fn asked(fails: u32, heights: &[u32], until: u32) -> (Option<u32>, u32) {
        let (asks, read) = (Cell::new(0), Cell::new(0));
        let ask = || {
            asks.set(asks.get() + 1);
            if asks.get() > fails {
                Ok(42)
            } else {
                bail!("no answer")
            }
        };
        let height = || {
            let h = heights[read.get().min(heights.len() - 1)];
            read.set(read.get() + 1);
            Ok(h)
        };
        let got = ask_until(ask, height, until, Net::Regtest, Duration::from_millis(1), |_| ()).unwrap();
        (got, asks.get())
    }

    #[test]
    fn a_hub_back_before_the_cutoff_is_heard() {
        assert_eq!(asked(2, &[100], 110), (Some(42), 3));
    }

    #[test]
    fn a_hub_never_answering_is_given_up_at_the_cutoff() {
        // the chain at 100 when it starts, then after each failed ask
        // 100, 101, ..: the sixth ask fails at 105
        let (got, asks) = asked(u32::MAX, &[100, 100, 101, 102, 103, 104, 105, 106], 105);
        assert_eq!((got, asks), (None, 6));
    }

    /// Resumed past the cutoff: asked once still, its answer taken.
    #[test]
    fn past_the_cutoff_it_asks_once() {
        assert_eq!(asked(u32::MAX, &[120], 110), (None, 1));
        assert_eq!(asked(0, &[120], 110), (Some(42), 1));
    }
}
