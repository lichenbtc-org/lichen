//! BABE under an SP1 statement on BLS12-381, from the opening to the hub's
//! answer, on a real gnark proof: the key and proof body of
//! succinctlabs/sp1#3086's `crates/verifier/tests/fixtures`, of a setup
//! upstream does not state (for tests only).

use std::sync::Arc;

use lichen_babe::opening::{answer, check, choose, Garbler};
use lichen_babe::setup::digits;
use lichen_babe::sp1::Key;
use lichen_babe::statement::{proof_from_seal, Kind, Proof};
use lichen_babe::Suite;
use lichen_btc::keys::Seed;
use rand_chacha::ChaCha20Rng;
use rand_core::SeedableRng;

const KEY: &[u8] = include_bytes!("fixtures/sp1_bls12_381_groth16_vk.bin");
const PROOF: &[u8] = include_bytes!("fixtures/sp1_bls12_381_groth16_proof.bin");
const VKEY: &str = "007060dbfebf63b4021307cec5fc2935d3c6c93d4c3328b7ee9b2cd2562b68eb";
const JOURNAL: [u8; 8] = [55, 0, 0, 0, 89, 0, 0, 0];

#[test]
fn the_cut_and_choose_under_a_real_sp1_proof() {
    let rng = &mut ChaCha20Rng::seed_from_u64(6);
    let key = Key::from_verified_setup(Suite::Bls12_381, KEY).unwrap();
    let kind = Kind::Sp1Own(hex::decode(VKEY).unwrap().try_into().unwrap(), Arc::new(key));
    let (n, m) = (3, 1);

    let g = Garbler::new(&Seed::from_label("alice/hp"), n, m, &kind, &JOURNAL);
    let commitments = g.commitments(|| {});
    let kept = choose(n, m, rng);
    let opened = g.open(&kept).unwrap();
    check(&commitments, &kept, g.dealing(), &opened, &kind, &JOURNAL, rng).unwrap();
    assert!(check(&commitments, &kept, g.dealing(), &opened, &kind, &[0; 8], rng).is_err());

    let proof = proof_from_seal(Suite::Bls12_381, PROOF).unwrap();
    assert!(kind.verify(&JOURNAL, &proof));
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
    assert!(!kind.verify(&JOURNAL, &altered));
    assert_eq!(altered.pi1_bits(), bits);
    assert!(answer(tries(), &opened, &bits, &revealed, &altered, |_, _| ()).is_none());
}
