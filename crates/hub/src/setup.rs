//! The hub's side of a contract's BABE setup (`lichen_proto::hp`): the
//! user garbles for the hub's statement, the hub keeps some of her
//! instances and checks the others, opened. The statement's terms and the
//! parties' keys for the dispute's front are the L2's ([`HubL2`]).
//!
//! Its keys as the prover (a Winternitz or a Lamport key for π1, adaptor keys) derive from
//! its seed. Of the setup it keeps `hp/<cid>.json` (the setup, her
//! commitment, the instances kept and their hashlocks, the opened ones'
//! shares) and the kept instances, `hp/<cid>/instance-<i>.bin`.

use anyhow::{ensure, Context, Result};
use lichen_babe::graph::{Graph, Pi1};
use lichen_babe::reveal::{AdaptorKeys, LamportKey, LamportPub, WotsKey};
use lichen_babe::opening::{check, choose};
use lichen_babe::setup::{Hash, Instance, VALUES};
use lichen_babe::Suite;
use lichen_btc::keys::Seed;
use lichen_proto::hp::{check_commit, HpCommit, HpKept, HpKeys, HpOffer, HpSetup, HpSetupRequest};
use lichen_proto::setup::{cut_and_choose, dealing_from_hex, Opened};
use lichen_proto::{OpenRequest, Presig, Record};
use rand_chacha::ChaCha20Rng;
use rand_core::SeedableRng;
use serde::{Deserialize, Serialize};

use crate::{HubL2, Inner};

pub(crate) fn contract_seed(seed: &str, cid: u32) -> Seed {
    Seed::from_label(&format!("{seed}/contract/{cid}/hp"))
}

/// The hub's Lamport key for π1 in contract `cid`.
pub(crate) fn hub_lamport(suite: Suite, seed: &str, cid: u32) -> LamportKey {
    LamportKey::new(&contract_seed(seed, cid), suite.digits())
}

/// The hub's Winternitz key for π1 in contract `cid`.
pub(crate) fn hub_wots(suite: Suite, seed: &str, cid: u32) -> WotsKey {
    WotsKey::new(suite, &contract_seed(seed, cid))
}

/// The public key a setup gives for π1: a Winternitz one (the Lamport one
/// empty) if the user took it, else a Lamport one.
pub(crate) fn pi1_keys(suite: Suite, seed: &str, cid: u32, wots: bool) -> (LamportPub, Option<lichen_wots::WotsPublic>) {
    match wots {
        true => (LamportPub(vec![]), Some(hub_wots(suite, seed, cid).public())),
        false => (hub_lamport(suite, seed, cid).public(), None),
    }
}

/// `assert`'s witness: π1's `digits` signed under the contract's key, the
/// variant its graph has (`pi1`).
pub(crate) fn assert_wire(suite: Suite, seed: &str, cid: u32, pi1: &Pi1, digits: &[u8]) -> Vec<Vec<u8>> {
    match pi1 {
        Pi1::Lamport(_) => Graph::assert_wire(&hub_lamport(suite, seed, cid).sign(digits)),
        Pi1::Wots(_) => Graph::assert_wire_wots(&hub_wots(suite, seed, cid).sign(digits)),
    }
}

/// The hub's adaptor keys in contract `cid`.
pub(crate) fn hub_adaptor(suite: Suite, seed: &str, cid: u32) -> AdaptorKeys {
    AdaptorKeys::new(&contract_seed(seed, cid), suite.digits())
}

/// What the hub keeps of a setup.
#[derive(Clone, Serialize, Deserialize)]
pub(crate) struct Prepared {
    pub(crate) setup: HpSetup,
    #[serde(default)]
    pub(crate) commit: Option<HpCommit>,
    #[serde(default)]
    pub(crate) kept: Vec<u32>,
    /// Each kept instance uploaded, its hashlock.
    #[serde(default, with = "lichen_babe::hexbytes::btree_fixed")]
    pub(crate) uploaded: std::collections::BTreeMap<u32, Hash>,
    /// The instances not kept, opened (at the opening).
    #[serde(default)]
    pub(crate) opened: Vec<Opened>,
}

impl<L: HubL2> Inner<L> {
    pub(crate) fn hp_dir(&self, cid: u32) -> std::path::PathBuf {
        self.cfg.dir.join("hp").join(cid.to_string())
    }
    fn hp_prepared_path(&self, cid: u32) -> std::path::PathBuf {
        self.cfg.dir.join("hp").join(format!("{cid}.json"))
    }
    pub(crate) fn hp_prepared(&self, cid: u32) -> Result<Prepared> {
        Ok(serde_json::from_slice(&std::fs::read(self.hp_prepared_path(cid)).with_context(|| format!("no setup for contract {cid}"))?)?)
    }
    fn hp_save(&self, cid: u32, p: &Prepared) -> Result<()> {
        std::fs::create_dir_all(self.cfg.dir.join("hp"))?;
        Ok(lichen_proto::files::write_atomic(&self.hp_prepared_path(cid), &serde_json::to_vec(p)?)?)
    }

    /// The setup for contract `cid` (`POST /hp/setup`): the statement's
    /// terms fixed (the deposit coin paid and confirmed; the L2's), and the
    /// hub's keys as the prover. Asked again, the same.
    pub(crate) fn hp_setup(&self, req: HpSetupRequest) -> Result<HpSetup> {
        let cid = req.cid;
        ensure!(self.deposits.lock().unwrap().contains_key(&cid), "no deposit asked for contract {cid}");
        ensure!(req.unit >= 1, "a unit of 0");
        if let Ok(p) = self.hp_prepared(cid) {
            ensure!(p.setup.deposit == req.deposit && p.setup.unit == req.unit && self.l2.same_setup(&p.setup, &req), "contract {cid}'s setup is for another deposit, unit or terms");
            return Ok(p.setup);
        }
        self.check_deposit(cid, &req.deposit)?;
        let l2 = self.l2.setup_terms(self, &req)?;
        let (n, m) = cut_and_choose(self.cfg.network);
        let suite = self.cfg.statement.suite();
        let (lamport, wots) = pi1_keys(suite, &self.cfg.seed, cid, req.wots);
        let setup = HpSetup { cid, n, m, unit: req.unit, deposit: req.deposit, lamport, wots, adaptor: hub_adaptor(suite, &self.cfg.seed, cid).public(), l2 };
        self.hp_save(cid, &Prepared { setup: setup.clone(), commit: None, kept: vec![], uploaded: Default::default(), opened: vec![] })?;
        Ok(setup)
    }

    /// The user's commitment to her instances (`POST /hp/commit`): the hub
    /// chooses the ones it keeps. Asked again with the same, the same.
    pub(crate) fn hp_commit(&self, c: HpCommit) -> Result<HpKept> {
        let cid = c.cid;
        let mut p = self.hp_prepared(cid)?;
        check_commit(&c, p.setup.n)?;
        self.l2.check_keys(&c.keys)?;
        dealing_from_hex(self.cfg.statement.suite(), &c.dealing, (p.setup.n - p.setup.m) as usize)?;
        if let Some(old) = &p.commit {
            ensure!(old.commitments == c.commitments && old.dealing == c.dealing && old.keys == c.keys, "contract {cid}'s instances are committed already");
            return Ok(HpKept { cid, kept: p.kept });
        }
        let rng = &mut ChaCha20Rng::from_seed(lichen_proto::fresh_rho());
        p.kept = choose(p.setup.n, p.setup.m, rng);
        p.commit = Some(c);
        self.hp_save(cid, &p)?;
        Ok(HpKept { cid, kept: p.kept })
    }

    /// A kept instance, uploaded (`POST /hp/instance/<cid>/<i>`, bytes):
    /// checked against the user's commitment, and kept.
    pub(crate) fn hp_upload(&self, url: &str, bytes: &[u8]) -> Result<String> {
        let (cid, i) = url["/hp/instance/".len()..].split_once('/').context("/hp/instance/<cid>/<i>")?;
        let (cid, i): (u32, u32) = (cid.parse()?, i.parse()?);
        let mut p = self.hp_prepared(cid)?;
        let commit = p.commit.as_ref().context("no instances committed")?;
        ensure!(p.kept.contains(&i), "instance {i} is not kept");
        let inst = Instance::from_bytes(self.cfg.statement.suite(), bytes).with_context(|| format!("instance {i} is no instance"))?;
        ensure!(hex::encode(inst.commitment()) == commit.commitments[i as usize - 1], "instance {i} is not the one committed");
        std::fs::create_dir_all(self.hp_dir(cid))?;
        std::fs::write(self.hp_dir(cid).join(format!("instance-{i}.bin")), bytes)?;
        p.uploaded.insert(i, inst.hmsg());
        self.hp_save(cid, &p)?;
        Ok(serde_json::json!({ "kept": i }).to_string())
    }

    /// The contract's keys from the user's opening request: every kept
    /// instance uploaded, the others opened, their shares on her dealing
    /// and each rebuilt to its commitment. The record's and the offer's
    /// (the pre-signatures to come, [`Inner::hp_presign`]); the L2's from
    /// the L2.
    pub(crate) fn hp_open_keys(&self, cid: u32, req: &OpenRequest, unit: bitcoin::Amount, t_close: u32) -> Result<(HpKeys, HpOffer)> {
        let mut p = self.hp_prepared(cid)?;
        let s = p.setup.clone();
        ensure!(s.unit == unit.to_sat() && s.deposit == req.deposit_coin.0, "the setup is for another unit or deposit than the opening's");
        let commit = p.commit.clone().context("no instances committed")?;
        let (l2_keys, l2_offer) = self.l2.open_keys(self, &s, &commit.keys, req, t_close)?;
        ensure!(p.kept.iter().all(|i| p.uploaded.contains_key(i)), "not every kept instance uploaded");
        let suite = self.cfg.statement.suite();
        let opened: Vec<_> = req.dispute.hp_opened.iter().map(|o| o.read(suite)).collect::<Result<_>>()?;
        let dealing = dealing_from_hex(suite, &commit.dealing, (s.n - s.m) as usize)?;
        let commitments: Vec<Hash> = commit.commitments.iter().map(|c| hex::decode(c)?.try_into().map_err(|_| anyhow::anyhow!("a commitment of other than 32 bytes"))).collect::<Result<_>>()?;
        let kind = self.cfg.statement.hp_kind()?;
        let journal = self.l2.setup_journal(cid, &s, &commit.keys)?;
        let start = std::time::Instant::now();
        check(&commitments, &p.kept, &dealing, &opened, &kind, &journal, &mut ChaCha20Rng::from_seed(lichen_proto::fresh_rho()))?;
        self.note(format!("contract {cid}: the user's {} opened instances checked in {:.1?}", opened.len(), start.elapsed()));
        p.opened = req.dispute.hp_opened.clone();
        self.hp_save(cid, &p)?;
        let windows = lichen_proto::hp::windows(self.cfg.network);
        let keys = HpKeys {
            hub_lamport: s.lamport,
            hub_wots: s.wots,
            hub_adaptor: s.adaptor,
            n: s.n,
            kept: p.kept.clone(),
            hmsg: p.kept.iter().map(|i| p.uploaded[i]).collect(),
            hp_windows: windows,
            deposit: s.deposit,
            hub_presigs: vec![],
            l2: l2_keys,
        };
        Ok((keys, HpOffer { hp_windows: windows, hp_presigs: vec![], l2: l2_offer }))
    }

    /// The hub's adaptor pre-signatures on `challenge_assert`, adapted to
    /// the user's dealing's points, into the record and the offer.
    pub(crate) fn hp_presign(&self, record: &mut Record, offer: &mut HpOffer, set: &[lichen_contract::Presign]) -> Result<()> {
        let cid = record.cid();
        let p = self.hp_prepared(cid)?;
        let commit = p.commit.as_ref().context("no instances committed")?;
        let suite = self.cfg.statement.suite();
        let dealing = dealing_from_hex(suite, &commit.dealing, (p.setup.n - p.setup.m) as usize)?;
        let msg = lichen_babe::graph::Graph::link_sighash(set, "challenge_assert")?;
        let presigs: Vec<[Presig; VALUES]> = hub_adaptor(suite, &self.cfg.seed, cid).presign(&msg, &lichen_babe::reveal::points(&dealing)).into_iter().map(|p| p.map(Presig::from)).collect();
        record.dispute.hub_presigs = presigs.clone();
        offer.hp_presigs = presigs;
        Ok(())
    }

    /// The user's signatures on what the hub keeps its own of from her
    /// (`wrongly_challenged`): its answer needs them.
    pub(crate) fn hp_accept(&self, record: &Record) -> Result<()> {
        let built = self.built(record)?;
        for p in built.presign(record.funding)?.iter().filter(|p| built.withheld(&p.name)) {
            let s = record.alice_sigs.get(&p.name).with_context(|| format!("the user didn't sign {}", p.name))?;
            p.verify_input(&record.pubs[0].payment, 0, s).with_context(|| format!("the user's signature on {}", p.name))?;
        }
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use lichen_babe::opening::{self, Garbler};
    use lichen_babe::statement::Kind;
    use lichen_babe::vsss::{deal, Dealing};
    use lichen_contract::{PartyKeys, Role};
    use lichen_proto::setup::dealing_to_hex;
    use lichen_proto::HpRequest;

    use super::*;

    /// The wallet's two large JSON requests, their values dummies of the
    /// encodings' sizes (the L2's `keys`, its own to size, left null).
    fn the_opening_requests_pass_the_body_limit(suite: Suite, dealing_bytes: usize, opened_bytes: usize) {
        let (n, m) = cut_and_choose(lichen_chain::Net::Mutinynet);
        assert_eq!((n, m), (78, 10));
        let degree = (n - m) as usize;
        let (_, one) = deal(1, degree, &mut ChaCha20Rng::from_seed([7; 32]));
        let dealing = dealing_to_hex(&Dealing { commitments: vec![one.commitments[0].clone(); suite.digits()] });
        assert_eq!(dealing.len(), 2 * dealing_bytes);
        dealing_from_hex(suite, &dealing, degree).unwrap();
        let commit = HpCommit { cid: u32::MAX, keys: serde_json::Value::Null, commitments: vec![hex::encode([0xff; 32]); n as usize], dealing };

        let hp_opened: Vec<Opened> = (m + 1..=n).map(|i| Opened::of(&opening::Opened { i, seed: [0xff; 32], shares: vec![[[0xff; 32]; VALUES]; suite.digits()] })).collect();
        assert_eq!(hp_opened.len(), degree);
        assert!(hp_opened.iter().all(|o| o.shares.len() == 2 * opened_bytes));
        let spk = bitcoin::ScriptBuf::from_bytes(vec![0x51; 34]);
        let mut alice = PartyKeys::from_seed(Role::User, Seed::from_label("alice")).public();
        alice.payout_spk = spk.clone();
        let most = bitcoin::Amount::MAX_MONEY.to_sat();
        let coin = (bitcoin::OutPoint::null(), bitcoin::TxOut { value: bitcoin::Amount::MAX_MONEY, script_pubkey: spk.clone() });
        let open = OpenRequest { alice, l2_address: [0xff; 32], deposit: most, liquidity: most, fee: most, reserve: most, dispute: HpRequest { hp_opened }, cid: u32::MAX, deposit_coin: coin, fee_spk: spk };

        for (route, body) in [("/hp/commit", serde_json::to_string(&commit).unwrap()), ("/open", serde_json::to_string(&open).unwrap())] {
            println!("{suite:?} {route}: {} B of {}, {} to spare", body.len(), crate::MAX_BODY, crate::MAX_BODY as i64 - body.len() as i64);
            assert!(body.len() < crate::MAX_BODY, "{suite:?} {route}: {} B", body.len());
        }
    }

    #[test]
    fn the_opening_requests_pass_the_body_limit_on_bn254() {
        the_opening_requests_pass_the_body_limit(Suite::Bn254, 2_313_432, 32_512);
    }

    #[test]
    fn the_opening_requests_pass_the_body_limit_on_bls12_381() {
        the_opening_requests_pass_the_body_limit(Suite::Bls12_381, 3_470_148, 48_768);
    }

    fn an_instance_passes_the_upload_limit(suite: Suite, bytes: usize) {
        let g = Garbler::new(&Seed::from_label("alice"), 2, 1, &Kind::Mock(suite), &[7; 68]);
        let len = g.instance(1).to_bytes().len();
        assert_eq!(len, bytes);
        assert!(len <= crate::MAX_INSTANCE);
    }

    #[test]
    fn an_instance_passes_the_upload_limit_on_bn254() {
        an_instance_passes_the_upload_limit(Suite::Bn254, 25_024_328);
    }

    #[test]
    fn an_instance_passes_the_upload_limit_on_bls12_381() {
        an_instance_passes_the_upload_limit(Suite::Bls12_381, 65_644_392);
    }
}
