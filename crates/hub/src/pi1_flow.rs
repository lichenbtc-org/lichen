//! A dispute under each way the hub signs π1, on regtest under mainnet's
//! relay policy: the setup's keys (as the user asks for them) checked and
//! kept, the hub's `assert`, the user's `challenge_assert` copying it, and
//! the secrets the hub extracts, through the same calls the hub and the
//! wallet make.

use lichen_babe::graph::{link_leaf, Front, FrontLink, Graph, Payout, Pi1, Windows};
use lichen_babe::reveal::{complete, points};
use lichen_babe::setup::Secret;
use lichen_babe::vsss::deal;
use lichen_babe::Suite;
use lichen_btc::bitcoin::{Amount, OutPoint, TxOut};
use lichen_btc::keys::Seed;
use lichen_btc::regtest::Regtest;
use lichen_contract::{ContractParams, Core, PartyKeys, PartyPubKeys, Role, Terms};
use lichen_proto::hp::{check_setup, HpKeys, HpSetup};
use lichen_proto::setup::{link_args, Asserted};
use rand_chacha::ChaCha20Rng;
use rand_core::{RngCore, SeedableRng};

use crate::setup::{assert_wire, hub_adaptor, pi1_keys};

/// A front of one link, `request`.
struct OneLink {
    terms: Terms,
    params: ContractParams,
    pubs: [PartyPubKeys; 2],
}

impl Front for OneLink {
    fn core(&self) -> Core<'_> {
        Core { terms: &self.terms, params: &self.params, pubs: &self.pubs, close_spk: &self.pubs[0].payout_spk }
    }
    fn links(&self) -> anyhow::Result<Vec<FrontLink>> {
        let ctx = self.core().ctx();
        Ok(vec![FrontLink {
            name: "request",
            poster: Role::User,
            leaf: link_leaf(&ctx, "request", true, |b| b),
            shape: vec![],
            extra: vec![],
            terminal: "request_timeout",
            window: 3,
            pays: Payout::User,
        }])
    }
    fn pay(&self, which: Payout, available: Amount) -> anyhow::Result<Vec<TxOut>> {
        let to = |r: Role| vec![TxOut { value: available, script_pubkey: self.pubs[r.idx()].payout_spk.clone() }];
        match which {
            Payout::Hub => Ok(to(Role::Hub)),
            Payout::User => Ok(to(Role::User)),
            Payout::Other(other) => anyhow::bail!("no payout {other}"),
        }
    }
    fn success(&self) -> Payout {
        Payout::Hub
    }
}

/// The setup the hub answers a request with (`wots` as asked), its keys
/// checked as the wallet checks them.
fn setup(suite: Suite, seed: &str, wots: bool) -> HpSetup {
    let (lamport, wots) = pi1_keys(suite, seed, 1, wots);
    let s = HpSetup { cid: 1, n: 4, m: 2, unit: 1_000, deposit: OutPoint::null(), lamport, wots, adaptor: hub_adaptor(suite, seed, 1).public(), l2: serde_json::Value::Null };
    check_setup(&s, suite).unwrap();
    s
}

/// The keys a contract keeps of `s`, as the hub and the wallet make them.
fn keys(s: HpSetup) -> HpKeys {
    HpKeys {
        hub_lamport: s.lamport,
        hub_wots: s.wots,
        hub_adaptor: s.adaptor,
        n: s.n,
        kept: vec![1, 2],
        hmsg: vec![[1; 32], [2; 32]],
        hp_windows: Windows { delta2: 3, delta1: 3 },
        deposit: s.deposit,
        hub_presigs: vec![],
        l2: serde_json::Value::Null,
    }
}

/// The dispute from the setup to the extraction, `wots` as the user asked.
fn dispute(suite: Suite, wots: bool) -> (u64, u64) {
    let seed = "hub/seed";
    let rt = Regtest::start_standard().unwrap();
    let rng = &mut ChaCha20Rng::seed_from_u64(7);
    let alice = PartyKeys::from_seed(Role::User, Seed::from_label("alice"));
    let hub = PartyKeys::from_seed(Role::Hub, Seed::from_label("hub"));
    let terms =
        Terms { id: 1, unit: Amount::from_sat(1_000), bits: 10, low_bits: 0, deposit: 400, t_close: 100_000, reserve_alice: Amount::from_sat(20_000), reserve_hub: Amount::from_sat(100_000), rest: 0, no_equiv: false };
    let front = OneLink { terms, params: ContractParams::regtest(Amount::ZERO), pubs: [alice.public(), hub.public()] };
    let keys = keys(setup(suite, seed, wots));
    assert_eq!(matches!(keys.pi1(), Pi1::Wots(_)), wots);
    let g = Graph::new(Box::new(front), keys.tail()).unwrap();
    let (funded, _) = rt.fund(&g.tree().unwrap().script_pubkey(), g.value()).unwrap();
    let set = g.presign(funded).unwrap();
    let tx = |name: &str, wire: Vec<Vec<u8>>| {
        let p = set.iter().find(|p| p.name == name).unwrap();
        p.finish(wire, &p.sign(&hub.payment).unwrap(), &p.sign(&alice.payment).unwrap())
    };

    // her dealing, and the hub's pre-signatures on challenge_assert
    let (dealer, dealing) = deal(suite.digits(), 2, rng);
    let msg = Graph::link_sighash(&set, "challenge_assert").unwrap();
    let akeys = hub_adaptor(suite, seed, 1);
    let presigs = akeys.presign(&msg, &points(&dealing));
    let digits: Vec<u8> = (0..suite.digits()).map(|_| (rng.next_u32() % 4) as u8).collect();
    rt.mine(6).unwrap();
    rt.send_and_confirm(&tx("request", vec![])).unwrap();

    // the hub asserts under the contract's key
    let assert_tx = tx("assert", assert_wire(suite, seed, 1, &g.tail.pi1, &digits));
    let assert_vsize = rt.test_accept(&assert_tx).unwrap();
    let (assert_id, _) = rt.send_and_confirm(&assert_tx).unwrap();

    // the user reads π1 off the chain and copies it into her challenge
    let asserted = Asserted::read(&g.tail.pi1, &link_args(&rt.get_tx(&assert_id).unwrap())).unwrap();
    assert_eq!(asserted.digits, digits);
    let secrets: Vec<Secret> = digits.iter().enumerate().map(|(d, v)| dealer.reveal(d, *v)).collect();
    let challenge_tx = tx("challenge_assert", asserted.challenge_wire(&complete(&presigs, &asserted.digits, &secrets)));
    let challenge_vsize = rt.test_accept(&challenge_tx).unwrap();
    let (challenge_id, _) = rt.send_and_confirm(&challenge_tx).unwrap();

    // the hub reads her digits and the secrets from the chain
    let posted = link_args(&rt.get_tx(&challenge_id).unwrap());
    assert_eq!(keys.extract(&presigs, &posted), Some((digits, secrets)));
    (assert_vsize, challenge_vsize)
}

fn a_dispute_under_each_key(suite: Suite) {
    let lamport = dispute(suite, false);
    let wots = dispute(suite, true);
    println!("{suite:?} assert, challenge_assert: Lamport {lamport:?} vB, Winternitz {wots:?} vB");
    assert!(wots.0 < lamport.0 && wots.1 < lamport.1);
}

#[test]
fn a_dispute_under_each_key_of_pi1() {
    a_dispute_under_each_key(Suite::Bn254);
}

#[test]
fn a_dispute_under_each_key_of_pi1_on_bls12_381() {
    a_dispute_under_each_key(Suite::Bls12_381);
}

/// The key a setup gives follows the request's flag: a Lamport key of every
/// digit, or a Winternitz one beside an empty Lamport.
fn the_key_asked_for(suite: Suite) {
    let (l, w) = (setup(suite, "s", false), setup(suite, "s", true));
    assert!(l.lamport.0.len() == suite.digits() && l.wots.is_none());
    assert!(w.lamport.0.is_empty() && w.wots.is_some());
}

#[test]
fn the_setup_gives_the_key_asked_for() {
    the_key_asked_for(Suite::Bn254);
}

#[test]
fn the_setup_gives_the_key_asked_for_on_bls12_381() {
    the_key_asked_for(Suite::Bls12_381);
}
