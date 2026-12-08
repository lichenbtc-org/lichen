//! A payout of a value the hub signed (`Core::pay_reduced`, for an L2
//! where the hub proves what Alice is owed) on regtest, under mainnet's
//! relay policy: confirmed, then every output `Core::owned` gives each
//! party spent by it, the hub's only after `delta`; Alice taking a hub
//! bit and the hub's reserve by `equiv_b` when it signed two values; the
//! same with a rest output, the contract of any size. And, without a node:
//! the Alice-signed builders unchanged under their old names, and the
//! hub's reserve below dust folding into the rest.
//!
//! And the layout without `equiv_b` (`Terms::no_equiv`), signed by either
//! party: two leaves a bit output, the signer's reserve paid to its
//! payout address, every owned output swept by its leaf on regtest; and
//! what a bit output's sweep weighs in each layout.

use bitcoin::script::Builder;
use bitcoin::{absolute, Amount, OutPoint, ScriptBuf, Transaction, TxOut};
use lichen_btc::keys::{xonly, Seed};
use lichen_btc::regtest::Regtest;
use lichen_btc::secp256k1::{Keypair, SECP256K1};
use lichen_btc::sighash::sign_tapscript;
use lichen_btc::taptree::{Leaf, TapTree};
use lichen_btc::tx::{build_spend, build_tx, Timelock};
use lichen_btc::witness::tapscript_witness;
use lichen_contract::payout::Word;
use lichen_contract::*;
use lichen_wots::{WotsParams, WotsSecret, WotsSig};

/// What the hub signs it owes her: bits 2, 3, 5 and 8 set.
const B_REDUCED: u32 = 300;

struct Fixture {
    alice: PartyKeys,
    hub: PartyKeys,
    terms: Terms,
    params: ContractParams,
    pubs: [PartyPubKeys; 2],
    /// Where the default returns her reserve: not her payout script.
    close: ScriptBuf,
    hub_b: WotsSecret,
}

fn fixture() -> Fixture {
    let alice = PartyKeys::from_seed(Role::User, Seed::from_label("alice"));
    let hub = PartyKeys::from_seed(Role::Hub, Seed::from_label("hub"));
    let terms = Terms {
        id: 1,
        unit: Amount::from_sat(1_000),
        bits: 10,
        low_bits: 0,
        deposit: 400,
        t_close: 100_000,
        reserve_alice: Amount::from_sat(20_000),
        reserve_hub: Amount::from_sat(100_000),
        rest: 0,
        no_equiv: false,
    };
    let pubs = [alice.public(), hub.public()];
    let close = payout_tree(&xonly(&Keypair::from_seckey_slice(SECP256K1, &[9; 32]).unwrap())).script_pubkey();
    Fixture { alice, hub, terms, params: ContractParams::regtest(Amount::ZERO), pubs, close, hub_b: WotsSecret::from_entropy(WotsParams::for_bytes(4), [5; 32]) }
}

impl Fixture {
    fn core(&self) -> Core<'_> {
        Core { terms: &self.terms, params: &self.params, pubs: &self.pubs, close_spk: &self.close }
    }
    fn sign(&self, value: u32) -> WotsSig {
        self.hub_b.sign(&value.to_be_bytes()).unwrap()
    }
}

/// A signature's wire, as the payout's leaves take it (bottom first).
fn wire(sig: &WotsSig) -> Vec<Vec<u8>> {
    sig.consumption_order().into_iter().rev().collect()
}

/// A confirmed transaction paying `outs`, from an output anyone spends.
fn pay(rt: &Regtest, outs: Vec<TxOut>) -> Transaction {
    let leaf = Builder::new().push_int(1).into_script();
    let tree = TapTree::new(vec![Leaf::new("any", leaf.clone(), Timelock::NONE)]).unwrap();
    let fee = Amount::from_sat(5_000);
    let (op, _) = rt.fund(&tree.script_pubkey(), outs.iter().map(|o| o.value).sum::<Amount>() + fee).unwrap();
    let mut tx = build_spend(op, &Timelock::NONE, outs);
    tx.input[0].witness = tapscript_witness(&[], &leaf, &tree.control_block("any").unwrap());
    rt.send_and_confirm(&tx).unwrap();
    tx
}

/// A spend of `owned` to `kp`'s key, each under `kp` and `wire`.
fn sweep(owned: &[Owned], kp: &Keypair, wire: &[Vec<u8>]) -> Transaction {
    let total: Amount = owned.iter().map(|o| o.out.value).sum();
    let to = ScriptBuf::new_p2tr(SECP256K1, xonly(kp), None);
    let inputs: Vec<(OutPoint, _)> = owned.iter().map(|o| (o.op, o.sequence)).collect();
    let mut tx = build_tx(&inputs, vec![TxOut { value: total - Amount::from_sat(5_000), script_pubkey: to }], absolute::LockTime::ZERO);
    let prevouts: Vec<TxOut> = owned.iter().map(|o| o.out.clone()).collect();
    for (n, o) in owned.iter().enumerate() {
        tx.input[n].witness = o.witness(&tx, n, &prevouts, kp, wire).unwrap();
    }
    tx
}

/// Output `vout` of `tx` spent by `tree`'s `leaf` with `args`, under
/// `kp`'s signature, at once.
fn spend(tx: &Transaction, vout: u32, tree: &TapTree, leaf: &str, args: Vec<Vec<u8>>, kp: &Keypair) -> Transaction {
    let prev = tx.output[vout as usize].clone();
    let l = tree.leaf(leaf).unwrap();
    let to = ScriptBuf::new_p2tr(SECP256K1, xonly(kp), None);
    let mut s = build_tx(&[(OutPoint { txid: tx.compute_txid(), vout }, l.timelock.sequence())], vec![TxOut { value: prev.value - Amount::from_sat(3_000), script_pubkey: to }], absolute::LockTime::ZERO);
    let mut w = args;
    w.push(sign_tapscript(kp, &s, 0, std::slice::from_ref(&prev), &l.script).unwrap().as_ref().to_vec());
    s.input[0].witness = tapscript_witness(&w, &l.script, &tree.control_block(leaf).unwrap());
    s
}

#[test]
fn a_payout_the_hub_signed_on_regtest() {
    let rt = Regtest::start_standard().unwrap();
    let f = fixture();
    let (core, ctx, t) = (f.core(), f.core().ctx(), f.terms);
    let key = f.hub_b.public();
    let floors = Amount::from_sat(7_000);
    let available = core.value() - floors;
    let outs = core.pay_reduced(&key, available).unwrap();
    // the bits, her reserve to her payout address, the hub's less the floors
    assert_eq!(outs.len(), t.bits as usize + 2);
    assert_eq!(outs[t.bits as usize], TxOut { value: t.reserve_alice, script_pubkey: f.pubs[0].payout_spk.clone() });
    assert_eq!(outs[t.bits as usize + 1].value, t.reserve_hub - floors);
    let signed = wire(&f.sign(B_REDUCED));

    // Each party sweeps what it owns: hers at once, the hub's after delta.
    let payout = pay(&rt, outs.clone());
    let hers = core.owned(&payout, &key, Role::Hub, Word::new(B_REDUCED), Role::User).unwrap();
    assert_eq!(hers.iter().map(|o| o.leaf.as_str()).collect::<Vec<_>>(), ["alice_bit_2", "alice_bit_3", "alice_bit_5", "alice_bit_8"]);
    rt.send_and_confirm(&sweep(&hers, &f.alice.payment, &signed)).unwrap();
    let its = core.owned(&payout, &key, Role::Hub, Word::new(B_REDUCED), Role::Hub).unwrap();
    assert_eq!(its.len(), 7, "six clear bits and its reserve");
    assert_eq!(its.last().unwrap().leaf, "hub_reserve");
    let swept = sweep(&its, &f.hub.payment, &signed);
    // its payout confirmed one block before her sweep; delta - 2 more and
    // the next block is still within delta
    rt.mine(u64::from(f.params.delta) - 3).unwrap();
    assert!(rt.test_accept(&swept).is_err(), "the hub's outputs before delta");
    rt.mine(1).unwrap();
    rt.send_and_confirm(&swept).unwrap();

    // The hub signed two values: she takes a clear bit and its reserve by
    // equiv_b, at once.
    let payout = pay(&rt, outs);
    let equiv: Vec<Vec<u8>> = wire(&f.sign(B_REDUCED + 1)).into_iter().chain(signed.clone()).collect();
    let bit9 = bit_tree_signed(&ctx, 9, &key, Role::Hub).unwrap();
    rt.send_and_confirm(&spend(&payout, 9, &bit9, "equiv_b_9", equiv.clone(), &f.alice.payment)).unwrap();
    let reserve = reserve_tree_signed(&ctx, &t, &key, Role::Hub).unwrap();
    rt.send_and_confirm(&spend(&payout, t.bits + 1, &reserve, &format!("equiv_b_{}", t.bits), equiv.clone(), &f.alice.payment)).unwrap();
    // not with one value signed twice, nor by the hub
    let again: Vec<Vec<u8>> = signed.iter().chain(&signed).cloned().collect();
    assert!(rt.test_accept(&spend(&payout, 7, &bit_out_tree(&f, 7), "equiv_b_7", again, &f.alice.payment)).is_err());
    assert!(rt.test_accept(&spend(&payout, 7, &bit_out_tree(&f, 7), "equiv_b_7", equiv, &f.hub.payment)).is_err());
}

/// A contract of 1 500 units (1 023 in ten bits, and a rest of 477): the
/// hub signs 1 200 as the word selecting the rest and 723 in the bits,
/// each party sweeps its own, the rest output among them, and the hub's
/// reserve after it; she takes the rest by `equiv_b` when the hub signed
/// two values.
#[test]
fn a_payout_with_a_rest_on_regtest() {
    let rt = Regtest::start_standard().unwrap();
    let mut f = fixture();
    f.terms.rest = 477;
    let (core, ctx, t) = (f.core(), f.core().ctx(), f.terms);
    assert_eq!(core.value(), Amount::from_sat(1_500_000) + t.reserves());
    let key = f.hub_b.public();
    let outs = core.pay_reduced(&key, core.value()).unwrap();
    // the ten bits, the rest, her reserve, the hub's
    assert_eq!(outs.len(), t.bits as usize + 3);
    assert_eq!(outs[t.bits as usize].value, Amount::from_sat(477_000));
    assert_eq!(outs[t.bits as usize + 1], TxOut { value: t.reserve_alice, script_pubkey: f.pubs[0].payout_spk.clone() });
    let word = t.payout().word(1_200).unwrap();
    assert_eq!(word, Word::new((1 << 10) | 723));
    let signed = wire(&f.sign(word.to_u32()));

    let payout = pay(&rt, outs.clone());
    let hers = core.owned(&payout, &key, Role::Hub, word, Role::User).unwrap();
    assert_eq!(hers.iter().map(|o| o.leaf.as_str()).collect::<Vec<_>>(), ["alice_bit_0", "alice_bit_1", "alice_bit_4", "alice_bit_6", "alice_bit_7", "alice_bit_9", "alice_bit_10"]);
    assert_eq!(hers.iter().map(|o| o.out.value).sum::<Amount>(), Amount::from_sat(1_200_000));
    rt.send_and_confirm(&sweep(&hers, &f.alice.payment, &signed)).unwrap();
    let its = core.owned(&payout, &key, Role::Hub, word, Role::Hub).unwrap();
    assert_eq!(its.iter().map(|o| o.leaf.as_str()).collect::<Vec<_>>(), ["hub_bit_2", "hub_bit_3", "hub_bit_5", "hub_bit_8", "hub_reserve"]);
    assert_eq!(its.last().unwrap().op.vout, t.bits + 2);
    rt.mine(u64::from(f.params.delta)).unwrap();
    rt.send_and_confirm(&sweep(&its, &f.hub.payment, &signed)).unwrap();

    // two values signed: she takes the rest output and the hub's reserve
    let payout = pay(&rt, outs);
    let equiv: Vec<Vec<u8>> = wire(&f.sign(word.to_u32() - 1)).into_iter().chain(signed).collect();
    let rest = bit_tree_signed(&ctx, t.bits, &key, Role::Hub).unwrap();
    rt.send_and_confirm(&spend(&payout, t.bits, &rest, &format!("equiv_b_{}", t.bits), equiv.clone(), &f.alice.payment)).unwrap();
    let reserve = reserve_tree_signed(&ctx, &t, &key, Role::Hub).unwrap();
    rt.send_and_confirm(&spend(&payout, t.bits + 2, &reserve, &format!("equiv_b_{}", t.bits + 1), equiv, &f.alice.payment)).unwrap();
}

/// A rest below `2^low_bits`, or not below `2^K`, is no contract's.
#[test]
fn a_rest_out_of_range_is_refused() {
    let mut f = fixture();
    f.terms.rest = 1 << f.terms.bits;
    assert!(f.core().pay_reduced(&f.hub_b.public(), f.core().value()).is_err());
    f.terms.rest = 3;
    f.terms.low_bits = 2;
    assert!(f.core().pay_reduced(&f.hub_b.public(), f.core().value()).is_err());
    f.terms.rest = 4;
    assert!(f.core().pay_reduced(&f.hub_b.public(), f.core().value()).is_ok());
}

fn bit_out_tree(f: &Fixture, i: u32) -> TapTree {
    bit_tree_signed(&f.core().ctx(), i, &f.hub_b.public(), Role::Hub).unwrap()
}

/// The hub's reserve less the floors, below dust, goes with the rest to
/// its payout address, outside `equiv_b`.
#[test]
fn the_hubs_reserve_below_dust_folds_into_the_rest() {
    let mut f = fixture();
    f.terms.low_bits = 2;
    let (core, t) = (f.core(), f.terms);
    let floors = t.reserve_hub - Amount::from_sat(100);
    let outs = core.pay_reduced(&f.hub_b.public(), core.value() - floors).unwrap();
    let bits = (t.bits - t.low_bits) as usize;
    assert_eq!(outs.len(), bits + 2, "no reserve output of the hub's");
    assert_eq!(outs[bits].script_pubkey, f.pubs[0].payout_spk);
    // bits 0 and 1 (3 units) and the 100 sats
    assert_eq!(outs[bits + 1], TxOut { value: Amount::from_sat(3_100), script_pubkey: f.pubs[1].payout_spk.clone() });
    // and her reserve must not be dust
    f.terms.reserve_alice = Amount::from_sat(100);
    assert!(f.core().pay_reduced(&f.hub_b.public(), f.core().value()).is_err());
}

/// The Alice-signed builders keep their names and their scripts.
#[test]
fn alice_signed_builders_are_unchanged() {
    let f = fixture();
    let (ctx, t) = (f.core().ctx(), f.terms);
    let b_key = WotsSecret::from_entropy(WotsParams::for_bytes(4), [6; 32]).public();
    for i in 0..t.bits {
        assert_eq!(bit_tree(&ctx, i, &b_key).unwrap().script_pubkey(), bit_tree_signed(&ctx, i, &b_key, Role::User).unwrap().script_pubkey());
        assert_eq!(bit_leaf(&ctx, i, &b_key, true).script, bit_leaf_signed(&ctx, i, &b_key, Role::User, true).script);
        assert_eq!(equiv_b_leaf(&ctx, i, &b_key).script, equiv_b_leaf_signed(&ctx, i, &b_key, Role::User).script);
    }
    assert_eq!(reserve_leaf(&ctx).script, reserve_leaf_signed(&ctx, Role::User).script);
    assert_eq!(reserve_tree(&ctx, &t, &b_key).unwrap().script_pubkey(), reserve_tree_signed(&ctx, &t, &b_key, Role::User).unwrap().script_pubkey());
    let available = f.core().value() - Amount::from_sat(7_000);
    let outs = payout_less(&ctx, &t, &b_key, available, Amount::ZERO, Amount::from_sat(7_000)).unwrap();
    assert_eq!(outs, payout_less_signed(&ctx, &t, &b_key, Role::User, available, Amount::ZERO, Amount::from_sat(7_000)).unwrap());
    assert_eq!(outs, f.core().pay_alice(&b_key, available).unwrap());
    // her bits wait delta; the hub's don't
    assert_eq!(bit_leaf(&ctx, 0, &b_key, true).timelock, Timelock::csv(f.params.delta));
    assert_eq!(bit_leaf(&ctx, 0, &b_key, false).timelock, Timelock::NONE);
    assert_eq!(bit_leaf_signed(&ctx, 0, &b_key, Role::Hub, true).timelock, Timelock::NONE);
    assert_eq!(bit_leaf_signed(&ctx, 0, &b_key, Role::Hub, false).timelock, Timelock::csv(f.params.delta));
}

/// The default returns her reserve to the script of its own, the hub's
/// share to its payout script; a dispute's payout still pays hers.
#[test]
fn the_default_returns_her_reserve_to_its_own_script() {
    let f = fixture();
    let core = f.core();
    assert_ne!(f.close, f.pubs[0].payout_spk);
    let escalate = Leaf::new("escalate".to_string(), Builder::new().push_int(1).into_script(), Timelock::NONE);
    let tree = core.tree(escalate).unwrap();
    let funding = OutPoint { txid: bitcoin::Txid::from_raw_hash(bitcoin::hashes::Hash::all_zeros()), vout: 0 };
    let default = core.default_tx(&tree, funding).unwrap();
    let outs = &default.tx.output;
    assert_eq!(outs.len(), 2);
    assert_eq!(outs[0], TxOut { value: f.terms.reserve_alice, script_pubkey: f.close.clone() });
    assert_eq!(outs[1], TxOut { value: core.value() - f.terms.reserve_alice, script_pubkey: f.pubs[1].payout_spk.clone() });
    let b_key = WotsSecret::from_entropy(WotsParams::for_bytes(4), [6; 32]).public();
    let paid = core.pay_alice(&b_key, core.value()).unwrap();
    assert!(paid.iter().all(|o| o.script_pubkey != f.close), "a dispute pays her payout script, never the default's");
}

/// With no reserve of hers (`r_A` 0) the default pays the hub alone, and a
/// total below dust is refused.
#[test]
fn the_default_without_a_user_reserve_pays_the_hub_alone() {
    let mut f = fixture();
    f.terms.reserve_alice = Amount::ZERO;
    let core = f.core();
    let outs = default_outputs(&core.ctx(), &f.terms, &f.close, core.value(), Amount::from_sat(2_000)).unwrap();
    assert_eq!(outs, vec![TxOut { value: core.value() - Amount::from_sat(2_000), script_pubkey: f.pubs[1].payout_spk.clone() }]);
    assert!(default_outputs(&core.ctx(), &f.terms, &f.close, Amount::from_sat(2_329), Amount::from_sat(2_000)).is_err());
    assert!(default_outputs(&core.ctx(), &f.terms, &f.close, Amount::from_sat(2_000), Amount::from_sat(2_000)).is_err());
}

/// The hub signed and she has no reserve: no output of hers, the hub's
/// reserve right after the bits, and `owned` finds it there; a reserve
/// below dust is still refused.
#[test]
fn a_payout_the_hub_signed_without_a_user_reserve_has_no_output_of_hers() {
    let mut f = fixture();
    f.terms.reserve_alice = Amount::ZERO;
    let (core, t) = (f.core(), f.terms);
    let key = f.hub_b.public();
    let floors = Amount::from_sat(7_000);
    let outs = core.pay_reduced(&key, core.value() - floors).unwrap();
    assert_eq!(outs.len(), t.bits as usize + 1);
    assert!(outs.iter().all(|o| o.script_pubkey != f.pubs[0].payout_spk));
    assert_eq!(outs[t.bits as usize].value, t.reserve_hub - floors);
    let payout = Transaction { version: bitcoin::transaction::Version::TWO, lock_time: absolute::LockTime::ZERO, input: vec![], output: outs };
    let its = core.owned(&payout, &key, Role::Hub, Word::new(B_REDUCED), Role::Hub).unwrap();
    let last = its.last().unwrap();
    assert_eq!((last.leaf.as_str(), last.op.vout, last.out.value), ("hub_reserve", t.bits, t.reserve_hub - floors));
    assert!(core.owned(&payout, &key, Role::Hub, Word::new(B_REDUCED), Role::User).unwrap().iter().all(|o| o.leaf.starts_with("alice_bit_")));
    // her reserve is none or not dust
    f.terms.reserve_alice = Amount::from_sat(100);
    assert!(f.core().pay_reduced(&key, f.core().value()).is_err());
}

/// The user signed and the reserves left, less the floors, are dust (none of
/// hers): no reserve output, the value goes with the rest to the hub, and
/// `owned` finds nothing of hers there.
#[test]
fn a_payout_the_user_signed_with_dust_reserves_has_no_reserve_output() {
    let mut f = fixture();
    f.terms.reserve_alice = Amount::ZERO;
    let (core, t) = (f.core(), f.terms);
    let b_key = WotsSecret::from_entropy(WotsParams::for_bytes(4), [6; 32]).public();
    let floors = t.reserve_hub - Amount::from_sat(200);
    let outs = core.pay_alice(&b_key, core.value() - floors).unwrap();
    // no reserve output: with low_bits 0 the 200 sats are left to the fee
    assert_eq!(outs.len(), t.bits as usize);
    assert!(outs.iter().all(|o| o.script_pubkey != f.pubs[1].payout_spk));
    // and with bits 0 and 1 unpaid, they go with those 3 units to the hub
    f.terms.low_bits = 2;
    let outs = f.core().pay_alice(&b_key, f.core().value() - floors).unwrap();
    let bits = (t.bits - 2) as usize;
    assert_eq!(outs.len(), bits + 1);
    assert_eq!(outs[bits], TxOut { value: Amount::from_sat(3_200), script_pubkey: f.pubs[1].payout_spk.clone() });
    let payout = Transaction { version: bitcoin::transaction::Version::TWO, lock_time: absolute::LockTime::ZERO, input: vec![], output: outs };
    let core = f.core();
    let hers = core.owned(&payout, &b_key, Role::User, Word::new(B_REDUCED), Role::User).unwrap();
    assert!(hers.iter().all(|o| o.leaf != "alice_reserve"));
    assert_eq!(hers.len(), 4, "her four set bits");
    // with a reserve of hers (not dust) the output is always there
    f.terms.low_bits = 0;
    f.terms.reserve_alice = Amount::from_sat(330);
    let outs = f.core().pay_alice(&b_key, f.core().value() - t.reserve_hub).unwrap();
    assert_eq!(outs[t.bits as usize].value, Amount::from_sat(330));
}

/// A fold of nothing without a reserve pays the hub alone; one below dust
/// for her is an error, never a gift to the hub.
#[test]
fn a_fold_without_a_user_reserve_pays_the_hub_alone_or_her_not_dust() {
    let mut f = fixture();
    f.terms.reserve_alice = Amount::ZERO;
    let core = f.core();
    let escalate = Leaf::new("escalate".to_string(), Builder::new().push_int(1).into_script(), Timelock::NONE);
    let tree = core.tree(escalate).unwrap();
    let funding = OutPoint { txid: bitcoin::Txid::from_raw_hash(bitcoin::hashes::Hash::all_zeros()), vout: 0 };
    let fee = Amount::from_sat(500);
    let fold = core.fold(&tree, funding, Amount::ZERO, fee).unwrap();
    assert_eq!(fold.tx.output, vec![TxOut { value: core.value() - fee, script_pubkey: f.pubs[1].payout_spk.clone() }]);
    for b in [1, 329] {
        assert!(core.fold(&tree, funding, Amount::from_sat(b), fee).is_err(), "{b} sats");
    }
    let fold = core.fold(&tree, funding, Amount::from_sat(330), fee).unwrap();
    assert_eq!(fold.tx.output[0], TxOut { value: Amount::from_sat(330), script_pubkey: f.pubs[0].payout_spk.clone() });
    // nothing left for anyone
    assert!(core.fold(&tree, funding, Amount::ZERO, core.value()).is_err());
}

/// The signer's one-time key and the word it signs, in a payout without
/// `equiv_b`: whoever signs, bits 2, 3, 5 and 8 are Alice's.
fn no_equiv_payout(f: &Fixture, signer: Role, floors: Amount) -> Vec<TxOut> {
    let (core, key) = (f.core(), f.hub_b.public());
    let available = core.value() - floors;
    match signer {
        Role::User => core.pay_alice(&key, available).unwrap(),
        Role::Hub => core.pay_reduced(&key, available).unwrap(),
    }
}

fn keypair(f: &Fixture, role: Role) -> &Keypair {
    match role {
        Role::User => &f.alice.payment,
        Role::Hub => &f.hub.payment,
    }
}

/// A payout without `equiv_b`, signed by `signer`, confirmed: the other
/// party sweeps its bits at once and the signer its own only after
/// `delta`; the signer's reserve was paid to its payout address, nothing
/// of it to sweep; no output has `equiv_b`.
fn a_payout_without_equiv_on_regtest(signer: Role) {
    let rt = Regtest::start_standard().unwrap();
    let mut f = fixture();
    f.terms.no_equiv = true;
    let (core, ctx, t) = (f.core(), f.core().ctx(), f.terms);
    let key = f.hub_b.public();
    let floors = Amount::from_sat(7_000);
    let outs = no_equiv_payout(&f, signer, floors);
    let bits = t.bits as usize;
    match signer {
        // both reserves less the floors, to Alice
        Role::User => {
            assert_eq!(outs.len(), bits + 1);
            assert_eq!(outs[bits], TxOut { value: t.reserves() - floors, script_pubkey: f.pubs[0].payout_spk.clone() });
        }
        // her reserve to her, the hub's less the floors to it
        Role::Hub => {
            assert_eq!(outs.len(), bits + 2);
            assert_eq!(outs[bits], TxOut { value: t.reserve_alice, script_pubkey: f.pubs[0].payout_spk.clone() });
            assert_eq!(outs[bits + 1], TxOut { value: t.reserve_hub - floors, script_pubkey: f.pubs[1].payout_spk.clone() });
        }
    }
    for i in 0..t.bits {
        let tree = payout_bit_tree(&ctx, &t, i, &key, signer).unwrap();
        assert_eq!(outs[i as usize].script_pubkey, tree.script_pubkey());
        assert_eq!(tree.leaves().len(), 2);
        assert!(tree.leaf(&format!("equiv_b_{i}")).is_err());
    }
    let signed = wire(&f.sign(B_REDUCED));
    let other = signer.other();

    let payout = pay(&rt, outs);
    let word = Word::new(B_REDUCED);
    let theirs = core.owned(&payout, &key, signer, word, other).unwrap();
    let ours = core.owned(&payout, &key, signer, word, signer).unwrap();
    let (alice_bits, hub_bits) = (["alice_bit_2", "alice_bit_3", "alice_bit_5", "alice_bit_8"], ["hub_bit_0", "hub_bit_1", "hub_bit_4", "hub_bit_6", "hub_bit_7", "hub_bit_9"]);
    let (theirs_names, ours_names): (&[&str], &[&str]) = if signer == Role::Hub { (&alice_bits, &hub_bits) } else { (&hub_bits, &alice_bits) };
    assert_eq!(theirs.iter().map(|o| o.leaf.as_str()).collect::<Vec<_>>(), theirs_names);
    assert_eq!(ours.iter().map(|o| o.leaf.as_str()).collect::<Vec<_>>(), ours_names, "the signer's bits only, no reserve");
    for o in theirs.iter().chain(&ours) {
        assert_eq!(o.tree.control_block(&o.leaf).unwrap().size(), 65);
    }
    rt.send_and_confirm(&sweep(&theirs, keypair(&f, other), &signed)).unwrap();
    let swept = sweep(&ours, keypair(&f, signer), &signed);
    rt.mine(u64::from(f.params.delta) - 3).unwrap();
    assert!(rt.test_accept(&swept).is_err(), "the signer's bits before delta");
    rt.mine(1).unwrap();
    rt.send_and_confirm(&swept).unwrap();
}

#[test]
fn a_payout_the_hub_signed_without_equiv_on_regtest() {
    a_payout_without_equiv_on_regtest(Role::Hub);
}

#[test]
fn a_payout_alice_signed_without_equiv_on_regtest() {
    a_payout_without_equiv_on_regtest(Role::User);
}

/// With a rest output, no `equiv_b` either, and the hub's reserve after it
/// at `K + 1`, to its payout address.
#[test]
fn a_payout_with_a_rest_without_equiv_has_no_reserve_to_sweep() {
    let mut f = fixture();
    f.terms.rest = 477;
    f.terms.no_equiv = true;
    let (core, t) = (f.core(), f.terms);
    let key = f.hub_b.public();
    let outs = core.pay_reduced(&key, core.value()).unwrap();
    assert_eq!(outs.len(), t.bits as usize + 3);
    assert_eq!(outs[t.bits as usize + 2], TxOut { value: t.reserve_hub, script_pubkey: f.pubs[1].payout_spk.clone() });
    let word = t.payout().word(1_200).unwrap();
    let payout = build_spend(OutPoint::null(), &Timelock::NONE, outs);
    let its = core.owned(&payout, &key, Role::Hub, word, Role::Hub).unwrap();
    assert_eq!(its.iter().map(|o| o.leaf.as_str()).collect::<Vec<_>>(), ["hub_bit_2", "hub_bit_3", "hub_bit_5", "hub_bit_8"]);
    let hers = core.owned(&payout, &key, Role::Hub, word, Role::User).unwrap();
    assert_eq!(hers.last().unwrap().leaf, "alice_bit_10");
    assert_eq!(hers.last().unwrap().op.vout, t.bits);
}

/// A bit output's control block and its sweep, in both layouts: the two
/// leaves of a tree without `equiv_b` are at depth 1 (65 bytes); of three
/// leaves one is at depth 1 and two at depth 2 (97), which of them by the
/// leaves' hashes. The leaves' scripts are the same in both, so a sweep
/// differs by the control block alone, 32 bytes, 8 vB.
#[test]
fn a_bit_output_without_equiv_is_cheaper_to_sweep() {
    let mut f = fixture();
    let key = f.hub_b.public();
    let signed = wire(&f.sign(B_REDUCED));
    // (control block, vsize) of the sweep of each of Alice's bits worth
    // more than the fee, by layout
    let mut by_layout = vec![];
    for no_equiv in [false, true] {
        f.terms.no_equiv = no_equiv;
        let core = f.core();
        let outs = core.pay_reduced(&key, core.value()).unwrap();
        let payout = build_spend(OutPoint::null(), &Timelock::NONE, outs);
        let hers = core.owned(&payout, &key, Role::Hub, Word::new(B_REDUCED), Role::User).unwrap();
        let sizes: Vec<(usize, usize)> = hers[1..].iter().map(|o| (o.tree.control_block(&o.leaf).unwrap().size(), sweep(std::slice::from_ref(o), &f.alice.payment, &signed).vsize())).collect();
        println!("no_equiv {no_equiv}: (control block bytes, sweep vB) of alice_bit_3, 5, 8: {sizes:?}");
        by_layout.push(sizes);
    }
    let (with, without) = (&by_layout[0], &by_layout[1]);
    assert!(without.iter().all(|(control, _)| *control == 65));
    assert!(with.iter().all(|(control, _)| [65, 97].contains(control)));
    assert!(with.iter().any(|(control, _)| *control == 97), "some bit leaf of the default layout is at depth 2");
    for ((c, v), (_, base)) in with.iter().zip(without) {
        assert_eq!(*v, base + (c - 65) / 4);
    }
}
