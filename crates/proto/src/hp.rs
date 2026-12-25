//! The exit where only the hub proves: BABE with the roles swapped, on
//! [`lichen_babe::graph`]'s graph (an L2's front, then BABE's tail). The
//! hub's statement is fixed at the opening by its journal, which the L2
//! makes from the setup's terms and the user's keys; the user garbles for
//! it.
//!
//! Its opening takes three steps before the request, each by the user:
//!
//! 1. **`POST /hp/setup`** ([`HpSetupRequest`]): the hub fixes the
//!    statement's terms (the L2's, in `l2`) and gives its prover's keys, a
//!    Winternitz key for π1 (a Lamport one to a user who didn't ask) and
//!    adaptor keys ([`HpSetup`]).
//! 2. **`POST /hp/commit`** ([`HpCommit`]): the user, having fixed her
//!    keys for the dispute (the L2's, in `keys`, so the journal), dealt the
//!    input secrets and built `N` instances, commits to them; the hub
//!    chooses the `M` it keeps ([`HpKept`]).
//! 3. **`POST /hp/instance/<cid>/<i>`** (bytes): she uploads each kept
//!    instance, which the hub checks against its commitment and keeps.
//!
//! Her opening request then opens the others ([`HpRequest`]). The hub's
//! offer carries its adaptor pre-signatures on `challenge_assert` and the
//! L2's keys of its own ([`HpOffer`]); the hub keeps its signatures on
//! `wrongly_challenged` from her, as she gives hers.

use std::collections::HashMap;

use anyhow::{ensure, Context, Result};
use bitcoin::secp256k1::XOnlyPublicKey;
use bitcoin::Amount;
use lichen_babe::graph::{Graph, Payout, Windows};
use lichen_babe::graph::Pi1;
use lichen_babe::reveal::{extract, extract_wots, LamportPub};
use lichen_babe::setup::{Hash, VALUES};
use lichen_babe::statement::Kind;
use lichen_babe::Suite;
use lichen_contract::Presign;
use lichen_wots::WotsPublic;
use serde::de::DeserializeOwned;
use serde::{Deserialize, Serialize};

use crate::setup::Opened;
use crate::{feerate, terminal_fee, Net, Presig, Record, Statement};

/// The user asks for a setup (`POST /hp/setup`), once she has paid her
/// deposit for contract `cid`; `l2`, the L2's terms she asks for. `wots`:
/// she takes a Winternitz key for π1 (a hub that doesn't know the flag
/// answers with a Lamport key, which she takes too).
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct HpSetupRequest {
    pub cid: u32,
    pub deposit: bitcoin::OutPoint,
    pub unit: u64,
    #[serde(default)]
    pub l2: serde_json::Value,
    #[serde(default, skip_serializing_if = "std::ops::Not::not")]
    pub wots: bool,
}

/// The hub's setup: the cut-and-choose (`n` instances, `m` kept), its
/// keys as the prover, and the statement's terms (the L2's, in `l2`). π1's
/// key is one of two: a Lamport key (`lamport` of every digit, no `wots`), or
/// a Winternitz key (`wots`, `lamport` empty).
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct HpSetup {
    pub cid: u32,
    pub n: u32,
    pub m: u32,
    pub unit: u64,
    pub deposit: bitcoin::OutPoint,
    pub lamport: LamportPub,
    #[serde(default, skip_serializing_if = "Option::is_none", with = "opt_wots")]
    pub wots: Option<WotsPublic>,
    pub adaptor: Vec<[XOnlyPublicKey; VALUES]>,
    #[serde(default)]
    pub l2: serde_json::Value,
}

/// An optional Winternitz key, as [`lichen_babe::hexbytes::wots`] writes it.
mod opt_wots {
    use super::*;
    use serde::{Deserializer, Serializer};

    pub fn serialize<S: Serializer>(k: &Option<WotsPublic>, s: S) -> Result<S::Ok, S::Error> {
        #[derive(Serialize)]
        struct W<'a>(#[serde(with = "lichen_babe::hexbytes::wots")] &'a WotsPublic);
        k.as_ref().map(W).serialize(s)
    }
    pub fn deserialize<'de, D: Deserializer<'de>>(d: D) -> Result<Option<WotsPublic>, D::Error> {
        #[derive(Deserialize)]
        struct W(#[serde(with = "lichen_babe::hexbytes::wots")] WotsPublic);
        Ok(Option::<W>::deserialize(d)?.map(|w| w.0))
    }
}

/// The user's commitment to her instances (`POST /hp/commit`): her keys
/// for the dispute (the L2's), each instance's hash (hex), and the
/// dealing's commitments ([`crate::setup::dealing_to_hex`]).
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct HpCommit {
    pub cid: u32,
    #[serde(default)]
    pub keys: serde_json::Value,
    pub commitments: Vec<String>,
    pub dealing: String,
}

/// The instances the hub keeps (1-based).
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct HpKept {
    pub cid: u32,
    pub kept: Vec<u32>,
}

/// In her opening request: the instances not kept, opened.
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct HpRequest {
    pub hp_opened: Vec<Opened>,
}

/// The hub's keys in an offer: BABE's windows, its adaptor pre-signatures
/// on `challenge_assert` (a digit and value), and the L2's keys of the
/// hub's (`l2`).
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct HpOffer {
    pub hp_windows: Windows,
    pub hp_presigs: Vec<[Presig; VALUES]>,
    #[serde(default)]
    pub l2: serde_json::Value,
}

/// The keys a contract keeps (in its [`Record`]): BABE's, and the L2's
/// (`l2`: the statement's terms, both parties' keys for the front).
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct HpKeys {
    /// The hub's key for π1, Lamport (`hub_lamport` of every digit, no
    /// `hub_wots`: every record made before Winternitz) or Winternitz
    /// (`hub_wots`, `hub_lamport` empty), and its adaptor keys.
    pub hub_lamport: LamportPub,
    #[serde(default, skip_serializing_if = "Option::is_none", with = "opt_wots")]
    pub hub_wots: Option<WotsPublic>,
    pub hub_adaptor: Vec<[XOnlyPublicKey; VALUES]>,
    /// The cut-and-choose: `n` instances, those kept, and their
    /// hashlocks.
    pub n: u32,
    pub kept: Vec<u32>,
    #[serde(with = "lichen_babe::hexbytes::vec_fixed")]
    pub hmsg: Vec<Hash>,
    pub hp_windows: Windows,
    /// The contract's deposit coin.
    pub deposit: bitcoin::OutPoint,
    /// The hub's adaptor pre-signatures on `challenge_assert`.
    #[serde(default)]
    pub hub_presigs: Vec<[Presig; VALUES]>,
    #[serde(default)]
    pub l2: serde_json::Value,
}

impl HpKeys {
    /// The L2's part, typed.
    pub fn l2<T: DeserializeOwned>(&self) -> Result<T> {
        serde_json::from_value(self.l2.clone()).context("the contract's L2 keys")
    }
    /// How the hub signs π1: Winternitz where the contract has its key,
    /// else Lamport.
    pub fn pi1(&self) -> Pi1 {
        match &self.hub_wots {
            Some(pk) => Pi1::Wots(pk.clone()),
            None => Pi1::Lamport(self.hub_lamport.clone()),
        }
    }
    /// What her challenge reveals, as the hub reads it from the posted
    /// `args`: π1's digits and the secrets of her completions of `presigs`.
    pub fn extract(&self, presigs: &[[lichen_btc::adaptor::AdaptorSig; VALUES]], args: &[Vec<u8>]) -> Option<(Vec<u8>, Vec<lichen_babe::setup::Secret>)> {
        match &self.hub_wots {
            Some(pk) => extract_wots(pk, presigs, args),
            None => extract(&self.hub_lamport, presigs, args),
        }
    }
    /// BABE's tail of the graph.
    pub fn tail(&self) -> lichen_babe::graph::Tail {
        lichen_babe::graph::Tail { pi1: self.pi1(), adaptor: self.hub_adaptor.clone(), hmsg: self.hmsg.clone(), windows: self.hp_windows }
    }
}

/// BABE's windows on a network: `Δ2` for her challenge (only a false
/// assertion, or a liar, gets there, so it can be long), `Δ1` for the
/// hub's answer.
pub fn windows(net: Net) -> Windows {
    let (delta2, delta1) = match net {
        // blocks every 150 ms in the tests
        Net::Regtest => (40, 40),
        // 30 s blocks: a day, 2 h
        Net::Mutinynet => (2880, 240),
        // 10 min blocks: a day, 6 h
        Net::Signet => (144, 36),
        Net::Testnet4 => (288, 72),
    };
    Windows { delta2, delta1 }
}

impl Statement {
    /// The hub's statement's kind: RISC Zero's or SP1's (the L2's guest),
    /// or the mock.
    pub fn hp_kind(&self) -> Result<Kind> {
        Ok(self.kind())
    }

    /// The curve of the statement's contracts: their π1 keys, dealings,
    /// instances and proofs are its.
    pub fn suite(&self) -> Suite {
        self.kind().suite()
    }

    fn kind(&self) -> Kind {
        match self.prover {
            crate::Prover::Risc0 => Kind::Risc0(self.image),
            crate::Prover::Sp1 => Kind::Sp1(self.image),
            crate::Prover::Mock => Kind::Mock(Suite::Bn254),
            crate::Prover::MockBls12_381 => Kind::Mock(Suite::Bls12_381),
        }
    }
}

impl Record {
    /// The dispute's keys.
    pub fn hp(&self) -> &HpKeys {
        &self.dispute
    }
}

/// A commitment's count: `n` instances.
pub fn check_commit(c: &HpCommit, n: u32) -> Result<()> {
    ensure!(c.commitments.len() == n as usize, "{} commitments for {n} instances", c.commitments.len());
    Ok(())
}

/// The keys of a setup for a statement of `suite`: π1's key, exactly one of
/// a Lamport key of a key a digit and a Winternitz key (of π1's parameters,
/// the Lamport one empty), and an adaptor key set per digit.
pub fn check_setup(s: &HpSetup, suite: Suite) -> Result<()> {
    let pi1 = match &s.wots {
        None => s.lamport.0.len() == suite.digits(),
        Some(pk) => s.lamport.0.is_empty() && pk.params == suite.wots_params() && pk.digits.len() == pk.params.total_digits() as usize,
    };
    ensure!(pi1 && s.adaptor.len() == suite.digits(), "π1's key (a Lamport one or a Winternitz one, not both) and an adaptor key set per digit of π1");
    ensure!(s.m >= 1 && s.m < s.n, "a cut-and-choose keeping {} of {}", s.m, s.n);
    Ok(())
}

/// What the heaviest of the user's terminal transactions (those paying
/// her claim) needs from her fee budget on `net`.
pub fn terminal_need(graph: &Graph, set: &[Presign], net: Net) -> Result<Amount> {
    let mut names = vec![];
    for l in graph.front.links()? {
        if l.pays == Payout::User {
            names.push(l.terminal.to_string());
        }
    }
    names.push("failure".into());
    let mut most = Amount::ZERO;
    for p in set.iter().filter(|p| !p.link && names.contains(&p.name)) {
        most = most.max(terminal_fee(&p.finish(vec![], &[0; 65], &[0; 65]), net));
    }
    Ok(most + lichen_chain::KeyFees::split_cost(feerate(net)))
}

/// A contract as a dispute needs it: its graph and pre-signed set, by
/// name.
pub struct Disputed {
    pub record: Record,
    pub graph: Graph,
    pub set: HashMap<String, Presign>,
}

impl Disputed {
    pub fn new(record: &Record, statement: &Statement, layer: &dyn crate::Layer) -> Result<Disputed> {
        let built = record.build(statement, layer)?;
        let set = record.presigned(&built)?.into_iter().map(|p| (p.name.clone(), p)).collect();
        Ok(Disputed { record: record.clone(), graph: built.0, set })
    }
    /// A pre-signed transaction with both signatures, `wire` below them.
    pub fn finish(&self, name: &str, wire: Vec<Vec<u8>>) -> Result<bitcoin::Transaction> {
        let p = self.set.get(name).with_context(|| format!("no pre-signed {name}"))?;
        let hub = self.record.hub_sigs.get(name).with_context(|| format!("no signature of the hub's on {name}"))?;
        let alice = self.record.alice_sigs.get(name).with_context(|| format!("no signature of the user's on {name}"))?;
        Ok(p.finish(wire, hub, alice))
    }
    pub fn txid(&self, name: &str) -> bitcoin::Txid {
        self.set[name].tx.compute_txid()
    }
    /// The front's last link: what `assert` spends.
    pub fn last_front(&self) -> Result<&'static str> {
        self.graph.front_names()?.pop().context("an empty front")
    }
    /// What `assert` put on chain: π1's digits (read under the hub's key)
    /// and the signature they are read from, to copy into her challenge.
    pub fn asserted(&self, assert: &bitcoin::Transaction) -> Result<crate::setup::Asserted> {
        crate::setup::Asserted::read(&self.graph.tail.pi1, &crate::setup::link_args(assert))
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use lichen_babe::reveal::{LamportKey, WotsKey};
    use lichen_btc::keys::Seed;

    const SUITE: Suite = Suite::Bn254;

    fn adaptor() -> Vec<[XOnlyPublicKey; VALUES]> {
        lichen_babe::reveal::AdaptorKeys::new(&Seed::from_label("hub"), SUITE.digits()).public()
    }
    fn setup(lamport: LamportPub, wots: Option<WotsPublic>) -> HpSetup {
        HpSetup { cid: 1, n: 4, m: 2, unit: 1_000, deposit: bitcoin::OutPoint::null(), lamport, wots, adaptor: adaptor(), l2: serde_json::Value::Null }
    }
    fn lamport() -> LamportPub {
        LamportKey::new(&Seed::from_label("hub"), SUITE.digits()).public()
    }
    fn wots() -> WotsPublic {
        WotsKey::new(SUITE, &Seed::from_label("hub")).public()
    }
    fn keys(s: HpSetup) -> HpKeys {
        HpKeys { hub_lamport: s.lamport, hub_wots: s.wots, hub_adaptor: s.adaptor, n: 4, kept: vec![1, 2], hmsg: vec![[1; 32], [2; 32]], hp_windows: Windows { delta2: 3, delta1: 3 }, deposit: s.deposit, hub_presigs: vec![], l2: serde_json::Value::Null }
    }

    /// A setup has exactly one key for π1, whole: a Lamport one of every
    /// digit, or a Winternitz one of π1's parameters beside an empty Lamport.
    #[test]
    fn a_setup_has_one_key_for_pi1() {
        check_setup(&setup(lamport(), None), SUITE).unwrap();
        check_setup(&setup(LamportPub(vec![]), Some(wots())), SUITE).unwrap();
        assert!(check_setup(&setup(lamport(), Some(wots())), SUITE).is_err(), "both");
        assert!(check_setup(&setup(LamportPub(vec![]), None), SUITE).is_err(), "neither");
        let short = LamportPub(lamport().0[..SUITE.digits() - 1].to_vec());
        assert!(check_setup(&setup(short, None), SUITE).is_err(), "a Lamport key short of a digit");
        let mut other = wots();
        other.params = lichen_wots::WotsParams::for_bytes(32);
        assert!(check_setup(&setup(LamportPub(vec![]), Some(other)), SUITE).is_err(), "a Winternitz key of other parameters");
        let mut cut = wots();
        cut.digits.pop();
        assert!(check_setup(&setup(LamportPub(vec![]), Some(cut)), SUITE).is_err(), "a Winternitz key short of a chain");
    }

    /// What a hub or a wallet of before Winternitz wrote or sends has no
    /// `wots` field and reads as Lamport, its graph unchanged; a Lamport
    /// setup or record is written without it, as before; both variants
    /// round trip, a record's keys flattened into it as they are.
    #[test]
    fn a_record_without_the_key_is_lamport() {
        let old = serde_json::to_value(setup(lamport(), None)).unwrap();
        assert!(!old.as_object().unwrap().contains_key("wots"));
        let s: HpSetup = serde_json::from_value(old).unwrap();
        assert!(s.wots.is_none() && s.lamport == lamport());
        let k = keys(s);
        let text = serde_json::to_string(&k).unwrap();
        assert!(!text.contains("hub_wots"));
        // the field names and shapes of before
        let mut old: serde_json::Map<String, serde_json::Value> = serde_json::from_str(&text).unwrap();
        assert_eq!(old.keys().cloned().collect::<std::collections::BTreeSet<_>>(), ["deposit", "hmsg", "hp_windows", "hub_adaptor", "hub_lamport", "hub_presigs", "kept", "l2", "n"].map(String::from).into());
        old.remove("hub_presigs");
        let back: HpKeys = serde_json::from_value(old.into()).unwrap();
        assert_eq!(back.pi1(), Pi1::Lamport(lamport()));
        assert_eq!(back.tail().pi1, k.tail().pi1);

        #[derive(Serialize, Deserialize)]
        struct Record {
            cid: u32,
            #[serde(flatten)]
            dispute: HpKeys,
        }
        for k in [k, keys(setup(LamportPub(vec![]), Some(wots())))] {
            let was = k.pi1();
            let text = serde_json::to_string(&Record { cid: 7, dispute: k }).unwrap();
            let r: Record = serde_json::from_str(&text).unwrap();
            assert_eq!((r.cid, r.dispute.pi1()), (7, was));
        }
        assert!(matches!(keys(setup(LamportPub(vec![]), Some(wots()))).pi1(), Pi1::Wots(_)));
    }

    /// The request's flag is written only when set, so a hub of before reads
    /// the request it always did; a request without it is a Lamport one.
    #[test]
    fn a_request_without_the_flag_asks_for_lamport() {
        let req = |wots| HpSetupRequest { cid: 1, deposit: bitcoin::OutPoint::null(), unit: 1_000, l2: serde_json::Value::Null, wots };
        assert!(!serde_json::to_string(&req(false)).unwrap().contains("wots"));
        assert!(serde_json::to_string(&req(true)).unwrap().contains(r#""wots":true"#));
        let old = serde_json::to_value(req(false)).unwrap();
        assert!(!serde_json::from_value::<HpSetupRequest>(old).unwrap().wots);
        // a hub of before answers a Lamport setup, and the wallet takes it
        let text = serde_json::to_string(&setup(lamport(), None)).unwrap();
        check_setup(&serde_json::from_str(&text).unwrap(), SUITE).unwrap();
        // a Winternitz one carries the key for an old wallet to refuse: its Lamport key is empty
        let w: serde_json::Value = serde_json::to_value(setup(LamportPub(vec![]), Some(wots()))).unwrap();
        assert_eq!(w["lamport"].as_array().unwrap().len(), 0);
    }

    #[test]
    fn a_setup_of_one_curve_is_refused_under_the_other() {
        for (made, other) in [(Suite::Bn254, Suite::Bls12_381), (Suite::Bls12_381, Suite::Bn254)] {
            let seed = Seed::from_label("hub");
            let adaptor = lichen_babe::reveal::AdaptorKeys::new(&seed, made.digits()).public();
            let lamport = LamportKey::new(&seed, made.digits()).public();
            let wots = WotsKey::new(made, &seed).public();
            for (lamport, wots) in [(lamport, None), (LamportPub(vec![]), Some(wots))] {
                let s = HpSetup { adaptor: adaptor.clone(), ..setup(lamport, wots) };
                check_setup(&s, made).unwrap();
                assert!(check_setup(&s, other).is_err());
            }
        }
    }
}
