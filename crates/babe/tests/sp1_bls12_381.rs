//! BABE under an SP1 statement on BLS12-381, from the opening to the hub's
//! answer, on real gnark proofs (for tests only): the key and proof body of
//! succinctlabs/sp1#3086's `crates/verifier/tests/fixtures`, of a setup
//! upstream does not state, and a whole proof as SP1's SDK wrote it there
//! under a development setup's key.

use std::sync::Arc;

use lichen_babe::opening::{answer, check, choose, Garbler};
use lichen_babe::setup::digits;
use lichen_babe::sp1::{seal_under, Key};
use lichen_babe::statement::{proof_from_seal, Kind, Proof};
use lichen_babe::Suite;
use lichen_btc::keys::Seed;
use rand_chacha::ChaCha20Rng;
use rand_core::SeedableRng;

const KEY: &[u8] = include_bytes!("fixtures/sp1_bls12_381_groth16_vk.bin");
const PROOF: &[u8] = include_bytes!("fixtures/sp1_bls12_381_groth16_proof.bin");
const VKEY: &str = "007060dbfebf63b4021307cec5fc2935d3c6c93d4c3328b7ee9b2cd2562b68eb";
const JOURNAL: [u8; 8] = [55, 0, 0, 0, 89, 0, 0, 0];

/// A proof of Licash's signet recovery statement guest on its benchmark
/// input, written whole by SP1's SDK at succinctlabs/sp1#3086 (commit
/// 3549a2730dd752524bb56913891f15b0270cbad9): `bytes()`, its public values
/// and the program's verifying key hash. Its keys are a development setup,
/// a local single-party one of SP1's wrap circuit whose secret nobody
/// verifiably destroyed: never to be trusted, for tests only.
const DEV_KEY: &[u8] = include_bytes!("fixtures/sp1_bls12_381_dev_groth16_vk.bin");
const DEV_PROOF: &[u8] = include_bytes!("fixtures/sp1_bls12_381_dev_proof.bin");
const DEV_VKEY: &str = "00f6c4be28cf82dc4d7ef7c9cd3005d331277046b4a693b142a05f633a5d0554";
const DEV_JOURNAL: &[u8] = include_bytes!("fixtures/sp1_bls12_381_dev_public_values.bin");

fn key(bytes: &[u8]) -> Arc<Key> {
    Arc::new(Key::from_verified_setup(Suite::Bls12_381, bytes).unwrap())
}

fn program(vkey: &str) -> [u8; 32] {
    hex::decode(vkey).unwrap().try_into().unwrap()
}

/// The flow of 3 instances, 1 kept, from the opening to the hub's answer.
fn cut_and_choose(kind: &Kind, journal: &[u8], seal: &[u8]) {
    let rng = &mut ChaCha20Rng::seed_from_u64(6);
    let (n, m) = (3, 1);

    let g = Garbler::new(&Seed::from_label("alice/hp"), n, m, kind, journal);
    let commitments = g.commitments(|| {});
    let kept = choose(n, m, rng);
    let opened = g.open(&kept).unwrap();
    check(&commitments, &kept, g.dealing(), &opened, kind, journal, rng).unwrap();
    assert!(check(&commitments, &kept, g.dealing(), &opened, kind, &vec![0; journal.len()], rng).is_err());

    let proof = proof_from_seal(Suite::Bls12_381, seal).unwrap();
    assert!(kind.verify(journal, &proof));
    let bits = proof.pi1_bits();
    let revealed = g.reveal(&digits(&bits));
    assert_eq!(revealed.len(), Suite::Bls12_381.digits());

    let instance = g.instance(kept[0]);
    assert_eq!(instance.commitment(), commitments[kept[0] as usize - 1]);
    let tries = || vec![(kept[0], Ok(instance.to_bytes()))];
    let (k, msg) = answer(tries(), &opened, &bits, &revealed, &proof, |_, e| panic!("{e:#}")).unwrap();
    assert_eq!(k, 0);
    assert!(instance.is_msg(&msg));

    let Proof::Bls12_381(mut altered) = proof.clone() else { unreachable!() };
    altered.c = -altered.c;
    let altered = Proof::Bls12_381(altered);
    assert!(!kind.verify(journal, &altered));
    assert_eq!(altered.pi1_bits(), bits);
    assert!(answer(tries(), &opened, &bits, &revealed, &altered, |_, _| ()).is_none());
}

#[test]
fn the_cut_and_choose_under_a_real_sp1_proof() {
    cut_and_choose(&Kind::Sp1Own(program(VKEY), key(KEY)), &JOURNAL, PROOF);
}

#[test]
fn a_development_setup_s_key_is_taken_as_sp1_wrote_it() {
    let dev = key(DEV_KEY);
    assert_eq!(dev.suite(), Suite::Bls12_381);
    assert_eq!(dev.bytes(), DEV_KEY);
}

#[test]
fn a_whole_proof_sp1_wrote_verifies_for_its_program_journal_and_key_only() {
    let dev = key(DEV_KEY);
    let seal = seal_under(DEV_PROOF, &dev).unwrap();
    assert_eq!(seal, &DEV_PROOF[DEV_PROOF.len() - 384..]);
    let proof = proof_from_seal(Suite::Bls12_381, seal).unwrap();
    let kind = Kind::Sp1Own(program(DEV_VKEY), dev.clone());
    assert!(kind.verify(DEV_JOURNAL, &proof));
    let mut journal = DEV_JOURNAL.to_vec();
    journal[0] ^= 1;
    assert!(!kind.verify(&journal, &proof));
    let mut other = program(DEV_VKEY);
    other[31] ^= 1;
    assert!(!Kind::Sp1Own(other, dev).verify(DEV_JOURNAL, &proof));
    assert!(!Kind::Sp1Own(program(DEV_VKEY), key(KEY)).verify(DEV_JOURNAL, &proof));
}

#[test]
fn a_whole_proof_sp1_wrote_gives_no_seal_unless_it_is_what_the_inputs_assume() {
    let dev = key(DEV_KEY);
    let refusal = |bytes: &[u8], key: &Key| seal_under(bytes, key).unwrap_err().to_string();
    assert!(refusal(DEV_PROOF, &key(KEY)).contains("another Groth16 key"));
    for (at, what) in [(35, "nonzero exit code"), (67, "another SP1 release"), (99, "nonzero nonce")] {
        let mut bad = DEV_PROOF.to_vec();
        bad[at] ^= 1;
        assert!(refusal(&bad, &dev).contains(what), "{at}");
    }
    assert!(refusal(&DEV_PROOF[..DEV_PROOF.len() - 1], &dev).contains("is 484 bytes, not 483"));
}

#[test]
fn the_cut_and_choose_under_a_whole_proof_sp1_wrote() {
    let dev = key(DEV_KEY);
    let seal = seal_under(DEV_PROOF, &dev).unwrap();
    cut_and_choose(&Kind::Sp1Own(program(DEV_VKEY), dev), DEV_JOURNAL, seal);
}
