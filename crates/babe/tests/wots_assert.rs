//! π1 asserted under the hub's Winternitz key, on regtest under mainnet's
//! relay policy, in a real [`Graph`] (its 2-of-2s, links and floors):
//! `assert` verifies the signature and its checksum, `challenge_assert`
//! copies it and completes, per digit, the pre-signature of the key its
//! value selects. And what a relayer or a miner can do to the witness
//! without changing a txid: re-encode a digit, which every reader reads as
//! the script does.

use lichen_babe::graph::{link_args, link_leaf, Front, FrontLink, Graph, Payout, Pi1, Tail, Windows};
use lichen_babe::reveal::{check_presigs, complete, extract, extract_wots, points, read_wots, reveal_args, reveal_args_wots, wots_digits, wots_reveal_verify, AdaptorKeys, LamportKey, WotsKey};
use lichen_babe::setup::{Secret, VALUES};
use lichen_babe::vsss::{deal, Dealer};
use lichen_babe::Suite;
use lichen_btc::adaptor::AdaptorSig;
use lichen_btc::bitcoin::script::Builder;
use lichen_btc::bitcoin::{absolute, Amount, Sequence, Transaction, TxOut};
use lichen_btc::hash160;
use lichen_btc::keys::Seed;
use lichen_btc::regtest::Regtest;
use lichen_btc::secp256k1::schnorr;
use lichen_btc::sighash::tapscript_sighash;
use lichen_btc::taptree::{Leaf, TapTree};
use lichen_btc::tx::{build_tx, Timelock};
use lichen_btc::witness::WitnessStack;
use lichen_contract::{ContractParams, Core, PartyKeys, PartyPubKeys, Presign, Role, Terms};
use lichen_wots::{WotsPublic, WotsSecret, WotsSig};
use rand_chacha::ChaCha20Rng;
use rand_core::{RngCore, SeedableRng};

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

fn hub_seed() -> Seed {
    Seed::from_label("hub/prover")
}

/// A contract funded and its `request` confirmed: `assert` is next.
struct Dispute {
    g: Graph,
    set: Vec<Presign>,
    hub: PartyKeys,
    alice: PartyKeys,
    dealer: Dealer,
    presigs: Vec<[AdaptorSig; VALUES]>,
    /// π1.
    digits: Vec<u8>,
}

impl Dispute {
    fn new(rt: &Regtest, pi1: Pi1) -> Dispute {
        let suite = pi1.suite().unwrap();
        let rng = &mut ChaCha20Rng::seed_from_u64(7);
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
        let front = OneLink { terms, params: ContractParams::regtest(Amount::ZERO), pubs: [alice.public(), hub.public()] };
        let akeys = AdaptorKeys::new(&hub_seed(), suite.digits());
        let tail = Tail { pi1, adaptor: akeys.public(), hmsg: vec![[1; 32], [2; 32]], windows: Windows { delta2: 3, delta1: 3 } };
        let g = Graph::new(Box::new(front), tail).unwrap();

        let (funded, _) = rt.fund(&g.tree().unwrap().script_pubkey(), g.value()).unwrap();
        let set = g.presign(funded).unwrap();

        // the user's dealing, and the hub's pre-signatures on challenge_assert
        let (dealer, dealing) = deal(suite.digits(), 2, rng);
        let msg = Graph::link_sighash(&set, "challenge_assert").unwrap();
        let pts = points(&dealing);
        let presigs = akeys.presign(&msg, &pts);
        assert!(check_presigs(&akeys.public(), &msg, &pts, &presigs));
        let digits = (0..suite.digits()).map(|_| (rng.next_u32() % 4) as u8).collect();

        let d = Dispute { g, set, hub, alice, dealer, presigs, digits };
        rt.mine(6).unwrap();
        rt.send_and_confirm(&d.tx("request", vec![])).unwrap();
        d
    }

    /// Pre-signed transaction `name` with both signatures, `wire` below them.
    fn tx(&self, name: &str, wire: Vec<Vec<u8>>) -> Transaction {
        let p = self.set.iter().find(|p| p.name == name).unwrap();
        p.finish(wire, &p.sign(&self.hub.payment).unwrap(), &p.sign(&self.alice.payment).unwrap())
    }

    fn leaf_len(&self, name: &str) -> usize {
        self.set.iter().find(|p| p.name == name).unwrap().leaf.len()
    }

    /// The user's completions of the pre-signatures for `digits`.
    fn completions(&self, digits: &[u8]) -> Vec<schnorr::Signature> {
        let secrets: Vec<Secret> = digits.iter().enumerate().map(|(d, v)| self.dealer.reveal(d, *v)).collect();
        complete(&self.presigs, digits, &secrets)
    }

    /// `assert` as the honest hub posts it.
    fn assert_tx(&self, wots: &WotsKey) -> Transaction {
        self.tx("assert", Graph::assert_wire_wots(&wots.sign(&self.digits)))
    }

    /// `challenge_assert` copying `sig` (read from the chain), completing for `digits`.
    fn challenge_tx(&self, sig: &WotsSig, digits: &[u8]) -> Transaction {
        self.tx("challenge_assert", Graph::challenge_wire(reveal_args_wots(sig, &self.completions(digits))))
    }

    /// What the hub reads, and the secrets it gets, from the mined `challenge_assert`.
    fn extracted(&self, wots: &WotsKey, challenge: &Transaction) -> (Vec<u8>, Vec<Secret>) {
        extract_wots(&wots.public(), &self.presigs, &link_args(challenge)).unwrap()
    }

    fn secrets(&self) -> Vec<Secret> {
        self.digits.iter().enumerate().map(|(d, v)| self.dealer.reveal(d, *v)).collect()
    }
}

/// The digit elements of a signature's consumption order (every other one).
fn map_digits(sig: &[Vec<u8>], f: impl Fn(&[u8]) -> Vec<u8>) -> Vec<Vec<u8>> {
    sig.iter().enumerate().map(|(i, e)| if i % 2 == 0 { f(e) } else { e.clone() }).collect()
}

/// A digit hashed forward: the chain reaches the key, the checksum doesn't.
fn forged(sig: &WotsSig) -> WotsSig {
    let n = (0..sig.params.message_digits as usize).find(|n| sig.digits[*n] < 15).unwrap();
    let mut f = sig.clone();
    f.digits[n] += 1;
    f.hashes[n] = hash160(&f.hashes[n]);
    f
}

#[test]
fn a_winternitz_assert_and_its_challenge_reveal_the_secrets_on_bn254() {
    a_winternitz_assert_and_its_challenge_reveal_the_secrets(Suite::Bn254);
}

#[test]
fn a_winternitz_assert_and_its_challenge_reveal_the_secrets_on_bls12_381() {
    a_winternitz_assert_and_its_challenge_reveal_the_secrets(Suite::Bls12_381);
}

fn a_winternitz_assert_and_its_challenge_reveal_the_secrets(suite: Suite) {
    let rt = Regtest::start_standard().unwrap();
    let wots = WotsKey::new(suite, &hub_seed());
    let d = Dispute::new(&rt, Pi1::Wots(wots.public()));
    let pk = wots.public();
    let sig = wots.sign(&d.digits);
    let honest = read_wots(&pk, &sig).unwrap();
    assert_eq!(wots_digits(&honest), d.digits);

    // a digit hashed forward, to assert another π1, fails the checksum
    let bad = d.tx("assert", Graph::assert_wire_wots(&forged(&honest).consumption_order()));
    assert!(rt.test_accept(&bad).is_err());
    // so does a signature of another key, a digit raised without its hash, a negative digit, a 5-byte one
    let other = WotsKey::new(suite, &Seed::from_label("another")).sign(&d.digits);
    let raised = map_digits(&sig, |e| if e == [3] { vec![4] } else { e.to_vec() });
    let negative = map_digits(&sig, |e| if e == [3] { vec![0x83] } else { e.to_vec() });
    let long = map_digits(&sig, |e| if e == [3] { vec![3, 0, 0, 0, 0] } else { e.to_vec() });
    for wire in [other, raised, negative, long] {
        assert!(rt.test_accept(&d.tx("assert", Graph::assert_wire_wots(&wire))).is_err());
    }
    if suite == Suite::Bls12_381 {
        // nor one the key made of a message with a padding bit set, which the challenge couldn't copy
        let secret = WotsSecret::from_entropy(suite.wots_params(), hub_seed().derive_bytes("babe/wots/pi1")[..32].try_into().unwrap());
        assert_eq!(secret.public(), pk);
        let mut padded = honest.message();
        *padded.last_mut().unwrap() ^= 1;
        let wire = secret.sign(&padded).unwrap().consumption_order();
        let err = rt.test_accept(&d.tx("assert", Graph::assert_wire_wots(&wire))).unwrap_err();
        assert!(err.contains("NUMEQUALVERIFY"), "{err}");
        assert_eq!(d.g.tail.pi1.read(&wire), None);
    }

    let assert_tx = d.assert_tx(&wots);
    let assert_vsize = rt.test_accept(&assert_tx).unwrap();
    let (assert_id, _) = rt.send_and_confirm(&assert_tx).unwrap();

    // the user reads π1 from the chain
    let mined = rt.get_tx(&assert_id).unwrap();
    assert_eq!(d.g.tail.pi1.read(&link_args(&mined)), Some(d.digits.clone()));
    let read = read_wots(&pk, &link_args(&mined)).unwrap();
    assert_eq!(read, honest);

    // a completion for another value of a digit doesn't satisfy its key
    let mut wrong = d.digits.clone();
    wrong[17] ^= 1;
    let mut sigs = d.completions(&d.digits);
    sigs[17] = d.completions(&wrong)[17];
    let bad = d.tx("challenge_assert", Graph::challenge_wire(reveal_args_wots(&read, &sigs)));
    let err = rt.test_accept(&bad).unwrap_err();
    assert!(err.contains("Invalid Schnorr signature"), "{err}");

    // a forged copy selects other keys with their valid completions, and fails the checksum
    let fake = forged(&read);
    assert!(rt.test_accept(&d.challenge_tx(&fake, &wots_digits(&fake))).is_err());

    let challenge_tx = d.challenge_tx(&read, &d.digits);
    let challenge_vsize = rt.test_accept(&challenge_tx).unwrap();
    let elements = match suite {
        Suite::Bn254 => 2 + 2 * 131 + 254 + 2,
        Suite::Bls12_381 => 2 + 2 * 195 + 381 + 2,
    };
    assert_eq!(challenge_tx.input[0].witness.len(), elements, "the stack: 2 signatures, π1's (262 or 390), its completions (254 or 381), the leaf and its control block");
    let (challenge_id, _) = rt.send_and_confirm(&challenge_tx).unwrap();
    println!("assert {assert_vsize} vB, challenge_assert {challenge_vsize} vB");

    // the hub reads the secrets of the digits it asserted
    let (got, secrets) = d.extracted(&wots, &rt.get_tx(&challenge_id).unwrap());
    assert_eq!((got, secrets), (d.digits.clone(), d.secrets()));
}

#[test]
fn a_digit_a_relayer_re_encodes_reads_the_same_on_bn254() {
    a_digit_a_relayer_re_encodes_reads_the_same(Suite::Bn254);
}

#[test]
fn a_digit_a_relayer_re_encodes_reads_the_same_on_bls12_381() {
    a_digit_a_relayer_re_encodes_reads_the_same(Suite::Bls12_381);
}

fn a_digit_a_relayer_re_encodes_reads_the_same(suite: Suite) {
    let rt = Regtest::start_standard().unwrap();
    let wots = WotsKey::new(suite, &hub_seed());
    let d = Dispute::new(&rt, Pi1::Wots(wots.public()));
    let pk = wots.public();
    let sig = wots.sign(&d.digits);
    assert!(sig.iter().step_by(2).any(|e| e == &[15]), "a digit of 15");

    // 15 as 0x10 is minimal, and the script clamps it: standard and the same txid
    let reencoded = map_digits(&sig, |e| if e == [15] { vec![0x10] } else { e.to_vec() });
    let honest = d.assert_tx(&wots);
    let relayed = d.tx("assert", Graph::assert_wire_wots(&reencoded));
    assert_eq!(relayed.compute_txid(), honest.compute_txid());
    assert_ne!(relayed.input[0].witness, honest.input[0].witness);
    rt.test_accept(&relayed).unwrap();
    let (id, _) = rt.send_and_confirm(&relayed).unwrap();

    let mined = rt.get_tx(&id).unwrap();
    assert_eq!(d.g.tail.pi1.read(&link_args(&mined)), Some(d.digits.clone()));
    let read = read_wots(&pk, &link_args(&mined)).unwrap();
    assert!(read.consumption_order().iter().step_by(2).all(|e| e != &[0x10]), "read as the script does, copied canonically");

    // the challenge copies the canonical signature; copying the posted elements verbatim is as valid
    let canonical = d.challenge_tx(&read, &d.digits);
    let verbatim = d.tx("challenge_assert", Graph::challenge_wire(link_args(&mined).into_iter().chain(d.completions(&d.digits).iter().map(|s| s.as_ref().to_vec())).collect()));
    rt.test_accept(&verbatim).unwrap();
    let (id, _) = rt.send_and_confirm(&canonical).unwrap();
    let (got, secrets) = d.extracted(&wots, &rt.get_tx(&id).unwrap());
    assert_eq!((got, secrets), (d.digits.clone(), d.secrets()));
}

#[test]
fn a_miner_may_include_digits_non_minimally_on_bn254() {
    a_miner_may_include_digits_non_minimally(Suite::Bn254);
}

#[test]
fn a_miner_may_include_digits_non_minimally_on_bls12_381() {
    a_miner_may_include_digits_non_minimally(Suite::Bls12_381);
}

fn a_miner_may_include_digits_non_minimally(suite: Suite) {
    let rt = Regtest::start_standard().unwrap();
    let wots = WotsKey::new(suite, &hub_seed());
    let d = Dispute::new(&rt, Pi1::Wots(wots.public()));
    let pk = wots.public();
    let sig = wots.sign(&d.digits);

    // every digit padded or negative-zero, 15 as the largest 4-byte number: consensus allows, policy doesn't
    let padded = map_digits(&sig, |e| match e {
        [] => vec![0x80],
        [15] => vec![0xff, 0xff, 0xff, 0x7f],
        [v] => vec![*v, 0],
        _ => unreachable!(),
    });
    let assert_tx = d.tx("assert", Graph::assert_wire_wots(&padded));
    assert!(rt.test_accept(&assert_tx).is_err(), "not standard");
    rt.mine_with(std::slice::from_ref(&assert_tx)).unwrap();
    let mined = rt.get_tx(&assert_tx.compute_txid()).unwrap();
    assert_eq!(link_args(&mined), padded);
    assert_eq!(d.g.tail.pi1.read(&link_args(&mined)), Some(d.digits.clone()));
    let read = read_wots(&pk, &link_args(&mined)).unwrap();
    assert_eq!(read, read_wots(&pk, &sig).unwrap());

    // a challenge as non-minimal as the assert, mined: the hub reads it
    let verbatim: Vec<Vec<u8>> = map_digits(&read.consumption_order(), |e| match e {
        [] => vec![0, 0, 0, 0x80],
        [v] => vec![*v, 0, 0],
        _ => unreachable!(),
    });
    let args: Vec<Vec<u8>> = verbatim.into_iter().chain(d.completions(&d.digits).iter().map(|s| s.as_ref().to_vec())).collect();
    let challenge_tx = d.tx("challenge_assert", Graph::challenge_wire(args));
    assert!(rt.test_accept(&challenge_tx).is_err(), "not standard");
    rt.mine_with(std::slice::from_ref(&challenge_tx)).unwrap();
    let (got, secrets) = d.extracted(&wots, &rt.get_tx(&challenge_tx.compute_txid()).unwrap());
    assert_eq!((got, secrets), (d.digits.clone(), d.secrets()));
}

/// Both variants in the same graph and node: the size of `assert` and
/// `challenge_assert`, and what the Winternitz challenge leaf asks of the
/// interpreter.
#[test]
fn winternitz_against_lamport_on_bn254() {
    winternitz_against_lamport(Suite::Bn254);
}

#[test]
fn winternitz_against_lamport_on_bls12_381() {
    winternitz_against_lamport(Suite::Bls12_381);
}

fn winternitz_against_lamport(suite: Suite) {
    let rt = Regtest::start_standard().unwrap();
    let mut rows = vec![];

    let key = LamportKey::new(&hub_seed(), suite.digits());
    let d = Dispute::new(&rt, Pi1::Lamport(key.public()));
    let assert_tx = d.tx("assert", Graph::assert_wire(&key.sign(&d.digits)));
    let a = rt.test_accept(&assert_tx).unwrap();
    let (id, _) = rt.send_and_confirm(&assert_tx).unwrap();
    let preimages: Vec<[u8; 20]> = link_args(&rt.get_tx(&id).unwrap()).iter().map(|p| p[..].try_into().unwrap()).collect();
    let sigs = d.completions(&d.digits);
    let challenge_tx = d.tx("challenge_assert", Graph::challenge_wire(reveal_args(&preimages, &sigs)));
    let c = rt.test_accept(&challenge_tx).unwrap();
    let (id, _) = rt.send_and_confirm(&challenge_tx).unwrap();
    let Pi1::Lamport(lpub) = &d.g.tail.pi1 else { unreachable!() };
    let (got, secrets) = extract(lpub, &d.presigs, &link_args(&rt.get_tx(&id).unwrap())).unwrap();
    assert_eq!((got, secrets), (d.digits.clone(), d.secrets()));
    let lamport_elements = challenge_tx.input[0].witness.len();
    rows.push(("Lamport", d.leaf_len("assert"), assert_tx.input[0].witness.size(), a, d.leaf_len("challenge_assert"), challenge_tx.input[0].witness.size(), c));

    let wots = WotsKey::new(suite, &hub_seed());
    let d = Dispute::new(&rt, Pi1::Wots(wots.public()));
    let assert_tx = d.assert_tx(&wots);
    let a_w = rt.test_accept(&assert_tx).unwrap();
    let (id, _) = rt.send_and_confirm(&assert_tx).unwrap();
    let read = read_wots(&wots.public(), &link_args(&rt.get_tx(&id).unwrap())).unwrap();
    let challenge_tx = d.challenge_tx(&read, &d.digits);
    let c_w = rt.test_accept(&challenge_tx).unwrap();
    rt.send_and_confirm(&challenge_tx).unwrap();
    rows.push(("Winternitz", d.leaf_len("assert"), assert_tx.input[0].witness.size(), a_w, d.leaf_len("challenge_assert"), challenge_tx.input[0].witness.size(), c_w));

    println!("{suite:?}: challenge_assert witness elements (leaf and control block included): Lamport {lamport_elements}, Winternitz {}", challenge_tx.input[0].witness.len());
    println!("{:<11} {:>12} {:>14} {:>10} {:>16} {:>18} {:>14}", "π1 key", "assert leaf", "assert witness", "assert vB", "challenge leaf", "challenge witness", "challenge vB");
    for r in &rows {
        println!("{:<11} {:>12} {:>14} {:>10} {:>16} {:>18} {:>14}", r.0, r.1, r.2, r.3, r.4, r.5, r.6);
    }
    // 2 + 262 + 254 or 2 + 390 + 381 initial elements (limit 1,000); 256 or 383 signature checks at 50 each against 50 + the witness's bytes (BIP 342)
    let (_, _, _, _, _, witness, _) = rows[1];
    println!("challenge sigops budget: {} used of {}", 50 * (suite.digits() + 2), 50 + witness);
    assert!(50 * (suite.digits() + 2) <= 50 + witness);
    assert!(a_w < a && c_w < c);
}

/// π1's key's own secret half: it signs any message of the key's size, its
/// padding included.
fn wots_secret(suite: Suite) -> WotsSecret {
    WotsSecret::from_entropy(suite.wots_params(), hub_seed().derive_bytes("babe/wots/pi1")[..32].try_into().unwrap())
}

/// `challenge_assert`'s reveal leaf alone, in a tree of its own, completed
/// for the dispute's digits.
struct RevealAlone {
    tree: TapTree,
    tx: Transaction,
    completions: Vec<Vec<u8>>,
}

impl RevealAlone {
    fn new(rt: &Regtest, d: &Dispute, pk: &WotsPublic) -> RevealAlone {
        let akeys = AdaptorKeys::new(&hub_seed(), d.digits.len());
        let leaf = wots_reveal_verify(Builder::new(), pk, &akeys.public()).push_int(1).into_script();
        let tree = TapTree::new(vec![Leaf::new("reveal", leaf.clone(), Timelock::NONE)]).unwrap();
        let (funded, prevout) = rt.fund(&tree.script_pubkey(), Amount::from_sat(1_000_000)).unwrap();
        let out = TxOut { value: Amount::from_sat(950_000), script_pubkey: tree.script_pubkey() };
        let tx = build_tx(&[(funded, Sequence::MAX)], vec![out], absolute::LockTime::ZERO);
        let msg = tapscript_sighash(&tx, 0, std::slice::from_ref(&prevout), &leaf).unwrap();
        let (dealer, dealing) = deal(d.digits.len(), 2, &mut ChaCha20Rng::seed_from_u64(8));
        let presigs = akeys.presign(&msg, &points(&dealing));
        let secrets: Vec<Secret> = d.digits.iter().enumerate().map(|(d, v)| dealer.reveal(d, *v)).collect();
        let completions = complete(&presigs, &d.digits, &secrets).iter().map(|s| s.as_ref().to_vec()).collect();
        RevealAlone { tree, tx, completions }
    }

    /// The spend copying `sig` (consumption order).
    fn spend(&self, sig: &[Vec<u8>]) -> Transaction {
        let mut w = WitnessStack::new();
        w.extend(sig.iter().cloned().chain(self.completions.iter().cloned()));
        let mut tx = self.tx.clone();
        tx.input[0].witness = w.build(&self.tree.leaf("reveal").unwrap().script, &self.tree.control_block("reveal").unwrap());
        tx
    }
}

/// Nibble 190's two low bits and nibble 191's four, each set in a message
/// the key itself signed: `assert`, the native reader and the reveal leaf,
/// spent on its own, all refuse it.
#[test]
fn a_padding_bit_is_refused_by_assert_the_reader_and_the_reveal_leaf_on_bls12_381() {
    let suite = Suite::Bls12_381;
    let rt = Regtest::start_standard().unwrap();
    let wots = WotsKey::new(suite, &hub_seed());
    let pk = wots.public();
    let d = Dispute::new(&rt, Pi1::Wots(pk.clone()));
    let secret = wots_secret(suite);
    assert_eq!(secret.public(), pk);
    let honest = read_wots(&pk, &wots.sign(&d.digits)).unwrap();
    let reveal = RevealAlone::new(&rt, &d, &pk);
    rt.test_accept(&reveal.spend(&honest.consumption_order())).unwrap();

    for flip in [0x01, 0x02, 0x04, 0x08, 0x10, 0x20] {
        let mut padded = honest.message();
        *padded.last_mut().unwrap() ^= flip;
        let sig = secret.sign(&padded).unwrap();
        assert!(pk.verify(&sig).is_ok(), "signed correctly");
        assert_eq!(wots_digits(&sig), d.digits, "π1's digits untouched");
        let wire = sig.consumption_order();

        let assert_tx = d.tx("assert", Graph::assert_wire_wots(&wire));
        let policy = rt.test_accept(&assert_tx).unwrap_err();
        assert!(policy.contains("NUMEQUALVERIFY"), "{flip:#x}: {policy}");
        let consensus = rt.mine_with_check(&assert_tx).unwrap_err();
        assert!(consensus.contains("NUMEQUALVERIFY"), "{flip:#x}: {consensus}");
        assert!(read_wots(&pk, &wire).is_none(), "{flip:#x}");
        assert_eq!(d.g.tail.pi1.read(&wire), None, "{flip:#x}");
        let challenge = reveal.spend(&wire);
        let policy = rt.test_accept(&challenge).unwrap_err();
        assert!(policy.contains("NUMEQUALVERIFY"), "{flip:#x}: {policy}");
        let consensus = rt.mine_with_check(&challenge).unwrap_err();
        assert!(consensus.contains("NUMEQUALVERIFY"), "{flip:#x}: {consensus}");
    }
}

/// BN254's padding nibble is checked nowhere: each of its bits set, `assert`,
/// the native reader and the reveal leaf all take the signature, and read the
/// same digits from it.
#[test]
fn a_padding_bit_is_taken_by_assert_the_reader_and_the_reveal_leaf_on_bn254() {
    let suite = Suite::Bn254;
    let rt = Regtest::start_standard().unwrap();
    let wots = WotsKey::new(suite, &hub_seed());
    let pk = wots.public();
    let d = Dispute::new(&rt, Pi1::Wots(pk.clone()));
    let secret = wots_secret(suite);
    assert_eq!(secret.public(), pk);
    let honest = read_wots(&pk, &wots.sign(&d.digits)).unwrap();
    let reveal = RevealAlone::new(&rt, &d, &pk);

    let padded = |flip: u8| {
        let mut msg = honest.message();
        *msg.last_mut().unwrap() ^= flip;
        secret.sign(&msg).unwrap().consumption_order()
    };
    for flip in [0x01, 0x02, 0x04, 0x08, 0x0f] {
        let wire = padded(flip);
        rt.test_accept(&d.tx("assert", Graph::assert_wire_wots(&wire))).unwrap();
        let read = read_wots(&pk, &wire).unwrap();
        assert_eq!(read.consumption_order(), wire);
        assert_eq!(d.g.tail.pi1.read(&wire), Some(d.digits.clone()), "{flip:#x}");
        rt.test_accept(&reveal.spend(&wire)).unwrap();
    }

    // and through the graph, mined: the hub reads the secrets of those digits
    let assert_tx = d.tx("assert", Graph::assert_wire_wots(&padded(0x0f)));
    let (id, _) = rt.send_and_confirm(&assert_tx).unwrap();
    let read = read_wots(&pk, &link_args(&rt.get_tx(&id).unwrap())).unwrap();
    let challenge_tx = d.challenge_tx(&read, &d.digits);
    let (id, _) = rt.send_and_confirm(&challenge_tx).unwrap();
    let (got, secrets) = d.extracted(&wots, &rt.get_tx(&id).unwrap());
    assert_eq!((got, secrets), (d.digits.clone(), d.secrets()));
}

/// π1s whose last digit takes each value (on BLS12-381 the one alone in its
/// nibble), the others random; two wholly random; all 0 and all 3.
fn last_digit_vectors(suite: Suite) -> Vec<Vec<u8>> {
    let rng = &mut ChaCha20Rng::seed_from_u64(9);
    let n = suite.digits();
    let mut random = || (0..n).map(|_| (rng.next_u32() % 4) as u8).collect::<Vec<u8>>();
    let mut vectors: Vec<Vec<u8>> = (0..4)
        .map(|v| {
            let mut digits = random();
            digits[n - 1] = v;
            digits
        })
        .collect();
    vectors.extend([random(), random(), vec![0; n], vec![3; n]]);
    vectors
}

fn every_value_of_the_last_digit_is_read_and_revealed_under_winternitz(suite: Suite) {
    let rt = Regtest::start_standard().unwrap();
    let wots = WotsKey::new(suite, &hub_seed());
    let pk = wots.public();
    for digits in last_digit_vectors(suite) {
        let mut d = Dispute::new(&rt, Pi1::Wots(pk.clone()));
        d.digits = digits;
        let (id, _) = rt.send_and_confirm(&d.assert_tx(&wots)).unwrap();
        let args = link_args(&rt.get_tx(&id).unwrap());
        let read = read_wots(&pk, &args).unwrap();
        assert_eq!(wots_digits(&read), d.digits);
        assert_eq!(d.g.tail.pi1.read(&args), Some(d.digits.clone()));

        let (id, _) = rt.send_and_confirm(&d.challenge_tx(&read, &wots_digits(&read))).unwrap();
        let (got, secrets) = d.extracted(&wots, &rt.get_tx(&id).unwrap());
        assert_eq!((got, secrets), (d.digits.clone(), d.secrets()));
    }
}

#[test]
fn every_value_of_the_last_digit_is_read_and_revealed_under_winternitz_on_bn254() {
    every_value_of_the_last_digit_is_read_and_revealed_under_winternitz(Suite::Bn254);
}

#[test]
fn every_value_of_the_last_digit_is_read_and_revealed_under_winternitz_on_bls12_381() {
    every_value_of_the_last_digit_is_read_and_revealed_under_winternitz(Suite::Bls12_381);
}

fn every_value_of_the_last_digit_is_read_and_revealed_under_lamport(suite: Suite) {
    let rt = Regtest::start_standard().unwrap();
    let key = LamportKey::new(&hub_seed(), suite.digits());
    let lpub = key.public();
    for digits in last_digit_vectors(suite) {
        let mut d = Dispute::new(&rt, Pi1::Lamport(lpub.clone()));
        d.digits = digits;
        let (id, _) = rt.send_and_confirm(&d.tx("assert", Graph::assert_wire(&key.sign(&d.digits)))).unwrap();
        let args = link_args(&rt.get_tx(&id).unwrap());
        let read = d.g.tail.pi1.read(&args).unwrap();
        assert_eq!(read, d.digits);
        let preimages: Vec<[u8; 20]> = args.iter().map(|p| p[..].try_into().unwrap()).collect();

        let challenge_tx = d.tx("challenge_assert", Graph::challenge_wire(reveal_args(&preimages, &d.completions(&read))));
        let (id, _) = rt.send_and_confirm(&challenge_tx).unwrap();
        let (got, secrets) = extract(&lpub, &d.presigs, &link_args(&rt.get_tx(&id).unwrap())).unwrap();
        assert_eq!((got, secrets), (d.digits.clone(), d.secrets()));
    }
}

#[test]
fn every_value_of_the_last_digit_is_read_and_revealed_under_lamport_on_bn254() {
    every_value_of_the_last_digit_is_read_and_revealed_under_lamport(Suite::Bn254);
}

#[test]
fn every_value_of_the_last_digit_is_read_and_revealed_under_lamport_on_bls12_381() {
    every_value_of_the_last_digit_is_read_and_revealed_under_lamport(Suite::Bls12_381);
}

/// One digit element of `assert`'s signature written otherwise, one at a
/// time: what policy and consensus say of it. The native reader reads the
/// signature exactly when consensus takes it, as the digits signed, and the
/// challenge built from that reading is mined.
fn each_encoding_of_a_digit_is_read_exactly_when_consensus_takes_it(suite: Suite) {
    // (the element signed, what replaces it, standard, valid)
    let cases: [(&[u8], &[u8], bool, bool); 11] = [
        (&[], &[0x80], false, true),
        (&[], &[0x00], false, true),
        (&[1], &[0x01, 0x00], false, true),
        (&[2], &[0x02, 0x00, 0x00, 0x00], false, true),
        (&[], &[0x00, 0x00, 0x00, 0x00, 0x00], false, false),
        (&[3], &[0x03, 0x00, 0x00, 0x00, 0x00], false, false),
        (&[1], &[0x81], false, false),
        (&[15], &[0x10], true, true),
        (&[15], &[0xff, 0xff, 0xff, 0x7f], true, true),
        (&[15], &[0x10, 0x00, 0x00, 0x00, 0x00], false, false),
        (&[3], &[0x10], false, false),
    ];
    let rt = Regtest::start_standard().unwrap();
    let wots = WotsKey::new(suite, &hub_seed());
    let pk = wots.public();
    for (signed, encoding, standard, valid) in cases {
        let d = Dispute::new(&rt, Pi1::Wots(pk.clone()));
        let mut sig = wots.sign(&d.digits);
        // a message digit's element, past the checksum's
        let first = 2 * pk.params.checksum_digits as usize;
        let at = (first..sig.len()).step_by(2).find(|i| sig[*i] == signed).unwrap();
        sig[at] = encoding.to_vec();
        let tx = d.tx("assert", Graph::assert_wire_wots(&sig));

        let policy = rt.test_accept(&tx);
        assert_eq!(policy.is_ok(), standard, "{encoding:?} for {signed:?}: policy {policy:?}");
        let consensus = rt.mine_with_check(&tx);
        println!("{suite:?} {signed:?} as {encoding:02x?}: policy {policy:?}, consensus {consensus:?}");
        assert_eq!(consensus.is_ok(), valid, "{encoding:?} for {signed:?}: consensus {consensus:?}");
        assert!(policy.err().is_none_or(|e| e.starts_with("mempool-script-verify-flag-failed")));
        assert!(consensus.err().is_none_or(|e| e.contains("block-script-verify-flag-failed")));

        if !valid {
            assert!(read_wots(&pk, &link_args(&tx)).is_none(), "{encoding:?}");
            assert_eq!(d.g.tail.pi1.read(&link_args(&tx)), None, "{encoding:?}");
            continue;
        }
        let args = link_args(&rt.get_tx(&tx.compute_txid()).unwrap());
        assert_eq!(args, sig, "mined as written");
        let read = read_wots(&pk, &args).unwrap();
        assert_eq!(wots_digits(&read), d.digits, "{encoding:?}");
        assert_eq!(d.g.tail.pi1.read(&args), Some(d.digits.clone()), "{encoding:?}");
        let challenge_tx = d.challenge_tx(&read, &wots_digits(&read));
        let (id, _) = rt.send_and_confirm(&challenge_tx).unwrap();
        let (got, secrets) = d.extracted(&wots, &rt.get_tx(&id).unwrap());
        assert_eq!((got, secrets), (d.digits.clone(), d.secrets()), "{encoding:?}");
    }
}

#[test]
fn each_encoding_of_a_digit_is_read_exactly_when_consensus_takes_it_on_bn254() {
    each_encoding_of_a_digit_is_read_exactly_when_consensus_takes_it(Suite::Bn254);
}

#[test]
fn each_encoding_of_a_digit_is_read_exactly_when_consensus_takes_it_on_bls12_381() {
    each_encoding_of_a_digit_is_read_exactly_when_consensus_takes_it(Suite::Bls12_381);
}
