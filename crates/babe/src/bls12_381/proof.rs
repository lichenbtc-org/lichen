//! The mock statement on BLS12-381, a proof's encoding, and π1 read back
//! from the bits `assert` signs.

use std::sync::OnceLock;

use anyhow::{ensure, Context, Result};
use ark_bls12_381::{Bls12_381, Fq, Fq2, Fr, G1Affine, G2Affine};
use ark_ec::AffineRepr;
use ark_ff::{BigInteger, PrimeField};
use ark_groth16::{Groth16, Proof, ProvingKey, VerifyingKey};
use ark_relations::r1cs::{ConstraintSynthesizer, ConstraintSystemRef, SynthesisError};
use ark_serialize::{CanonicalDeserialize, CanonicalSerialize};
use ark_snark::SNARK;
use ark_std::rand::{rngs::StdRng, SeedableRng};
use sha2::{Digest, Sha256};

use super::field::BITS;
use super::garble::g1_part;

/// A verifying key and the public input under it.
#[derive(Clone, Debug)]
pub struct Statement {
    pub vk: VerifyingKey<Bls12_381>,
    pub public: Vec<Fr>,
}

/// Whether `proof` is valid for `statement`.
pub fn verify(statement: &Statement, proof: &Proof<Bls12_381>) -> bool {
    Groth16::<Bls12_381>::verify(&statement.vk, &statement.public, proof).unwrap_or(false)
}

/// The mock's circuit: knowledge of `w` equal to the public `y`.
#[derive(Clone)]
struct Echo(Option<Fr>);

impl ConstraintSynthesizer<Fr> for Echo {
    fn generate_constraints(self, cs: ConstraintSystemRef<Fr>) -> Result<(), SynthesisError> {
        use ark_relations::lc;
        let w = cs.new_witness_variable(|| self.0.ok_or(SynthesisError::AssignmentMissing))?;
        let y = cs.new_input_variable(|| self.0.ok_or(SynthesisError::AssignmentMissing))?;
        cs.enforce_constraint(lc!() + w, lc!() + ark_relations::r1cs::Variable::One, lc!() + y)
    }
}

/// The mock's keys, from a fixed seed: the same for everyone.
fn mock_keys() -> &'static (ProvingKey<Bls12_381>, VerifyingKey<Bls12_381>) {
    static KEYS: OnceLock<(ProvingKey<Bls12_381>, VerifyingKey<Bls12_381>)> = OnceLock::new();
    KEYS.get_or_init(|| Groth16::<Bls12_381>::circuit_specific_setup(Echo(None), &mut StdRng::seed_from_u64(0xbabe)).expect("the mock's setup"))
}

/// The mock's public input for a journal.
fn mock_input(journal: &[u8]) -> Fr {
    Fr::from_le_bytes_mod_order(&Sha256::digest(journal))
}

/// The mock statement for `journal`.
pub fn mock(journal: &[u8]) -> Statement {
    Statement { vk: mock_keys().1.clone(), public: vec![mock_input(journal)] }
}

/// A mock proof for `journal`.
pub fn mock_prove(journal: &[u8]) -> Proof<Bls12_381> {
    let rng = &mut StdRng::from_seed(Sha256::digest(journal).into());
    Groth16::<Bls12_381>::prove(&mock_keys().0, Echo(Some(mock_input(journal))), rng).expect("the mock's proof")
}

/// A proof's bytes: its three points, compressed (192 bytes).
pub fn proof_to_bytes(p: &Proof<Bls12_381>) -> Vec<u8> {
    let mut v = Vec::new();
    p.serialize_compressed(&mut v).expect("serialize");
    v
}

pub fn proof_from_bytes(b: &[u8]) -> Option<Proof<Bls12_381>> {
    Proof::deserialize_compressed(b).ok()
}

/// A proof from a Groth16 seal (384 bytes: A, B, C, each coordinate 48
/// bytes big-endian, B's as `x.c1, x.c0, y.c1, y.c0`, as gnark writes a
/// proof uncompressed): its points on the curve, in the group.
pub fn proof_from_seal(seal: &[u8]) -> Result<Proof<Bls12_381>> {
    ensure!(seal.len() == 384, "a Groth16 seal is 384 bytes, not {}", seal.len());
    let fq = |i: usize| -> Result<Fq> {
        let be = &seal[48 * i..48 * (i + 1)];
        let x = Fq::from_be_bytes_mod_order(be);
        ensure!(x.into_bigint().to_bytes_be() == be, "a coordinate beyond the field");
        Ok(x)
    };
    let g1 = |i: usize| -> Result<G1Affine> {
        let p = G1Affine::new_unchecked(fq(i)?, fq(i + 1)?);
        ensure!(p.is_on_curve() && p.is_in_correct_subgroup_assuming_on_curve(), "not a G1 point");
        Ok(p)
    };
    let b = G2Affine::new_unchecked(Fq2::new(fq(3)?, fq(2)?), Fq2::new(fq(5)?, fq(4)?));
    ensure!(b.is_on_curve() && b.is_in_correct_subgroup_assuming_on_curve(), "not a G2 point");
    Ok(Proof { a: g1(0).context("A")?, b, c: g1(6).context("C")? })
}

/// π2 and π3 as the hub hands them over, off chain (compressed).
pub fn pi23_to_bytes(p: &Proof<Bls12_381>) -> (Vec<u8>, Vec<u8>) {
    let (mut b, mut c) = (Vec::new(), Vec::new());
    p.b.serialize_compressed(&mut b).expect("serialize");
    p.c.serialize_compressed(&mut c).expect("serialize");
    (b, c)
}

/// π1 from the 762 bits `assert` signs (x then y, little-endian; the
/// point at infinity as (0, 0)), if they are a point of the curve: its G1
/// part ([`g1_part`]), as the garbled circuit computes on.
pub fn pi1_from_bits(bits: &[bool]) -> Option<G1Affine> {
    if bits.len() != 2 * BITS {
        return None;
    }
    let fq = |b: &[bool]| Fq::from_bigint(<Fq as PrimeField>::BigInt::from_bits_le(b));
    let (x, y) = (fq(&bits[..BITS])?, fq(&bits[BITS..])?);
    if x == Fq::from(0u64) && y == Fq::from(0u64) {
        return Some(G1Affine::zero());
    }
    let p = G1Affine::new_unchecked(x, y);
    p.is_on_curve().then(|| g1_part(&p))
}

/// The whole proof: π1's bits, as `assert` signs them on chain, and π2
/// and π3 as the hub hands them over ([`pi23_to_bytes`]).
pub fn proof_of(bits: &[bool], pi2: &[u8], pi3: &[u8]) -> Option<Proof<Bls12_381>> {
    Some(Proof {
        a: pi1_from_bits(bits)?,
        b: CanonicalDeserialize::deserialize_compressed(pi2).ok()?,
        c: CanonicalDeserialize::deserialize_compressed(pi3).ok()?,
    })
}
