//! π1 off G1 on BLS12-381, through the cut-and-choose to the hub's answer:
//! what the user reads from the bits (her decision to challenge) and what the
//! hub's garbled circuit computes on them (whether it can answer) agree.

use ark_bls12_381::{Fq, Fr, G1Affine};
use ark_ec::{AffineRepr, CurveGroup};
use ark_ff::{PrimeField, UniformRand};
use ark_std::rand::Rng;
use lichen_babe::opening::{answer, check, choose, Garbler};
use lichen_babe::setup::digits;
use lichen_babe::statement::{mock_prove, pi23_to_bytes, proof_of, Kind, Proof};
use lichen_babe::Suite;
use lichen_btc::keys::Seed;
use rand_chacha::ChaCha20Rng;
use rand_core::SeedableRng;

const JOURNAL: [u8; 68] = [7; 68];
const SUITE: Suite = Suite::Bls12_381;

/// `1 − z`: the exponent of the curve's cofactor part, each of these primes
/// once in it.
const H_EFF: u64 = 0xd201_0000_0001_0001;
const SMALL_ORDERS: [u64; 5] = [3, 11, 10177, 859267, 52437899];

/// `p` times `k` by double-and-add: arkworks' projective multiplication
/// (GLV) is right in G1 only.
fn times(p: G1Affine, k: &[u64]) -> G1Affine {
    p.mul_bigint(k).into_affine()
}

fn random_point(rng: &mut ChaCha20Rng) -> G1Affine {
    loop {
        if let Some(p) = G1Affine::get_point_from_x_unchecked(Fq::rand(rng), rng.gen()) {
            return p;
        }
    }
}

/// A point of the cofactor part, its G1 part cleared.
fn cofactor_point(rng: &mut ChaCha20Rng) -> G1Affine {
    let t = times(random_point(rng), Fr::MODULUS.as_ref());
    assert!(!t.is_zero() && times(t, &[H_EFF]).is_zero());
    t
}

fn of_order(q: u64, rng: &mut ChaCha20Rng) -> G1Affine {
    assert_eq!(H_EFF % q, 0);
    loop {
        let t = times(times(random_point(rng), Fr::MODULUS.as_ref()), &[H_EFF / q]);
        if !t.is_zero() {
            assert!(times(t, &[q]).is_zero());
            return t;
        }
    }
}

#[test]
fn the_holder_and_the_hub_agree_on_a_pi1_off_g1() {
    let rng = &mut ChaCha20Rng::seed_from_u64(25);
    let kind = Kind::Mock(SUITE);
    let (n, m) = (3, 1);
    let g = Garbler::new(&Seed::from_label("alice/hp"), n, m, &kind, &JOURNAL);
    let commitments = g.commitments(|| {});
    let kept = choose(n, m, rng);
    let opened = g.open(&kept).unwrap();
    check(&commitments, &kept, g.dealing(), &opened, &kind, &JOURNAL, rng).unwrap();
    let instance = g.instance(kept[0]);
    let bytes = instance.to_bytes();

    let proof = mock_prove(SUITE, &JOURNAL);
    let Proof::Bls12_381(honest) = proof.clone() else { unreachable!() };
    let (pi2, pi3) = pi23_to_bytes(&proof);
    let with_a = |a: G1Affine| Proof::Bls12_381(ark_groth16::Proof { a, ..honest.clone() });
    let answers = |bits: &[bool], proof: &Proof| {
        let tries = vec![(kept[0], Ok(bytes.clone()))];
        let msg = answer(tries, &opened, bits, &g.reveal(&digits(bits)), proof, |_, _| ());
        msg.inspect(|(_, msg)| assert!(instance.is_msg(msg))).is_some()
    };

    let mut torsion: Vec<G1Affine> = SMALL_ORDERS.iter().map(|q| of_order(*q, rng)).collect();
    torsion.push(cofactor_point(rng));

    // A + T: she reads A, a valid proof, and doesn't challenge; it could answer
    for t in &torsion {
        let posted = (honest.a + t).into_affine();
        assert!(!posted.is_in_correct_subgroup_assuming_on_curve(), "{t}");
        let bits = with_a(posted).pi1_bits();
        let read = proof_of(SUITE, &bits, &pi2, &pi3).unwrap();
        assert_eq!(read, proof, "{t}");
        assert!(kind.verify(&JOURNAL, &read), "{t}");
        assert!(answers(&bits, &read), "{t}");
    }

    // T alone, or any point off G1: she challenges, and it can't answer
    let off = random_point(rng);
    assert!(!off.is_in_correct_subgroup_assuming_on_curve());
    for posted in torsion.into_iter().chain([off]) {
        let bits = with_a(posted).pi1_bits();
        let read = proof_of(SUITE, &bits, &pi2, &pi3).unwrap();
        assert!(!kind.verify(&JOURNAL, &read), "{posted}");
        let negated = Proof::Bls12_381(ark_groth16::Proof { c: -honest.c, ..honest.clone() });
        // `answer` reads π2 and π3 only: the valid proof's, then others
        for forged in [read, negated] {
            assert!(!answers(&bits, &forged), "{posted}");
        }
    }
}
