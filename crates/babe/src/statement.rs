//! The statement BABE verifies, as both parties build it. With the hub
//! proving ([`crate::graph`]), the hub's statement (an L2's guest):
//! RISC Zero's (its guest's receipt wrapped in Groth16, [`crate::risc0`]),
//! SP1's (its program's proof in Groth16, [`crate::sp1`], under SP1's
//! public key or the contract's own), or the mock (a Groth16 proof of a toy
//! circuit, for tests of the protocol). RISC Zero's and SP1's public key are
//! on BN254; a contract's own key and the mock, on either curve.
//! Either way its public input is the contract's journal, fixed at opening.
//! And a proof's encoding, and π1 read back from the bits `assert` signs.
//!
//! Whatever decodes bytes is told their suite.

use std::sync::Arc;

use anyhow::Result;

use crate::{bls12_381, bn254, Suite};

/// An image id from its hex (64 digits, surrounding space ignored).
pub fn image_id(hex: &str) -> [u8; 32] {
    core::array::from_fn(|i| u8::from_str_radix(&hex.trim()[2 * i..2 * i + 2], 16).expect("hex"))
}

/// Which statement.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Kind {
    /// RISC Zero's receipt of the hub's statement guest (its image id),
    /// in Groth16.
    Risc0([u8; 32]),
    /// SP1's proof of the hub's statement program (its verifying key's
    /// hash, big-endian), in Groth16 under SP1's public key.
    Sp1([u8; 32]),
    /// The same, under a key of the contract's own setup, on its curve.
    Sp1Own([u8; 32], Arc<crate::sp1::Key>),
    /// A proof anyone can make: for tests of the protocol, not of the
    /// claim.
    Mock(Suite),
}

/// A [`Kind`] for one contract's journal: the verifying key and the public
/// input.
#[derive(Clone, Debug)]
pub enum Statement {
    Bn254(Box<bn254::proof::Statement>),
    Bls12_381(Box<bls12_381::proof::Statement>),
}

/// A Groth16 proof.
#[derive(Clone, Debug, PartialEq)]
pub enum Proof {
    Bn254(ark_groth16::Proof<ark_bn254::Bn254>),
    Bls12_381(ark_groth16::Proof<ark_bls12_381::Bls12_381>),
}

impl Kind {
    pub fn suite(&self) -> Suite {
        match self {
            Kind::Risc0(_) | Kind::Sp1(_) => Suite::Bn254,
            Kind::Sp1Own(_, key) => key.suite(),
            Kind::Mock(suite) => *suite,
        }
    }

    pub fn statement(&self, journal: &[u8]) -> Statement {
        let bn254 = |vk, public| Statement::Bn254(Box::new(bn254::proof::Statement { vk, public }));
        match self {
            Kind::Risc0(id) => bn254(crate::risc0::verifying_key(), crate::risc0::public_inputs(id, journal).to_vec()),
            Kind::Sp1(vkey) => bn254(crate::sp1::verifying_key(), crate::sp1::public_inputs(vkey, journal).to_vec()),
            Kind::Sp1Own(vkey, key) => key.statement(vkey, journal),
            Kind::Mock(Suite::Bn254) => Statement::Bn254(Box::new(bn254::proof::mock(journal))),
            Kind::Mock(Suite::Bls12_381) => Statement::Bls12_381(Box::new(bls12_381::proof::mock(journal))),
        }
    }

    /// Whether `proof` is valid for the contract of `journal`.
    pub fn verify(&self, journal: &[u8], proof: &Proof) -> bool {
        self.statement(journal).verify(proof)
    }
}

impl Statement {
    pub fn suite(&self) -> Suite {
        match self {
            Statement::Bn254(_) => Suite::Bn254,
            Statement::Bls12_381(_) => Suite::Bls12_381,
        }
    }

    /// Whether `proof` is valid for it: never one of another suite.
    pub fn verify(&self, proof: &Proof) -> bool {
        match (self, proof) {
            (Statement::Bn254(s), Proof::Bn254(p)) => bn254::proof::verify(s, p),
            (Statement::Bls12_381(s), Proof::Bls12_381(p)) => bls12_381::proof::verify(s, p),
            _ => false,
        }
    }
}

impl Proof {
    pub fn suite(&self) -> Suite {
        match self {
            Proof::Bn254(_) => Suite::Bn254,
            Proof::Bls12_381(_) => Suite::Bls12_381,
        }
    }

    /// π1's bits, as `assert` signs them and the garbled circuit takes
    /// them.
    pub fn pi1_bits(&self) -> Vec<bool> {
        match self {
            Proof::Bn254(p) => bn254::gadget::input(&bn254::we::pi1(p)),
            Proof::Bls12_381(p) => bls12_381::gadget::input(&bls12_381::we::pi1(p)),
        }
    }
}

/// A mock proof for `journal`.
pub fn mock_prove(suite: Suite, journal: &[u8]) -> Proof {
    match suite {
        Suite::Bn254 => Proof::Bn254(bn254::proof::mock_prove(journal)),
        Suite::Bls12_381 => Proof::Bls12_381(bls12_381::proof::mock_prove(journal)),
    }
}

/// A proof's bytes: its three points, compressed (128 bytes on BN254, 192
/// on BLS12-381).
pub fn proof_to_bytes(p: &Proof) -> Vec<u8> {
    match p {
        Proof::Bn254(p) => bn254::proof::proof_to_bytes(p),
        Proof::Bls12_381(p) => bls12_381::proof::proof_to_bytes(p),
    }
}

pub fn proof_from_bytes(suite: Suite, b: &[u8]) -> Option<Proof> {
    match suite {
        Suite::Bn254 => bn254::proof::proof_from_bytes(b).map(Proof::Bn254),
        Suite::Bls12_381 => bls12_381::proof::proof_from_bytes(b).map(Proof::Bls12_381),
    }
}

/// A proof from a Groth16 seal (A, B, C, each coordinate big-endian, B's as
/// `x.c1, x.c0, y.c1, y.c0`; 256 bytes on BN254, RISC Zero's and SP1's, as
/// gnark and Solidity write it; 384 on BLS12-381, SP1's, as gnark writes a
/// proof uncompressed): its points on the curve, in the group.
pub fn proof_from_seal(suite: Suite, seal: &[u8]) -> Result<Proof> {
    Ok(match suite {
        Suite::Bn254 => Proof::Bn254(bn254::proof::proof_from_seal(seal)?),
        Suite::Bls12_381 => Proof::Bls12_381(bls12_381::proof::proof_from_seal(seal)?),
    })
}

/// π2 and π3 as the hub hands them over, off chain (compressed).
pub fn pi23_to_bytes(p: &Proof) -> (Vec<u8>, Vec<u8>) {
    match p {
        Proof::Bn254(p) => bn254::proof::pi23_to_bytes(p),
        Proof::Bls12_381(p) => bls12_381::proof::pi23_to_bytes(p),
    }
}

/// The whole proof: π1's bits, as `assert` signs them on chain (x then y,
/// little-endian; the point at infinity as (0, 0)), and π2 and π3 as the
/// hub hands them over ([`pi23_to_bytes`]). None if π1's bits are no point
/// of the curve, or of another suite's length. On BLS12-381, π1 is its G1
/// part, as the garbled circuit computes on.
pub fn proof_of(suite: Suite, bits: &[bool], pi2: &[u8], pi3: &[u8]) -> Option<Proof> {
    match suite {
        Suite::Bn254 => bn254::proof::proof_of(bits, pi2, pi3).map(Proof::Bn254),
        Suite::Bls12_381 => bls12_381::proof::proof_of(bits, pi2, pi3).map(Proof::Bls12_381),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn a_mock_proof_and_its_round_trips(suite: Suite, len: usize, pi23: (usize, usize)) {
        let j = [7u8; 68];
        let p = mock_prove(suite, &j);
        assert!(Kind::Mock(suite).verify(&j, &p));
        assert!(!Kind::Mock(suite).verify(&[8u8; 68], &p), "another contract's");
        assert_eq!(proof_from_bytes(suite, &proof_to_bytes(&p)), Some(p.clone()));
        assert_eq!(proof_to_bytes(&p).len(), len);
        let (b, c) = pi23_to_bytes(&p);
        assert_eq!((b.len(), c.len()), pi23);
        assert_eq!(proof_of(suite, &p.pi1_bits(), &b, &c), Some(p));
        // bits that are no point
        let mut bits = mock_prove(suite, &j).pi1_bits();
        bits[3] ^= true;
        assert_eq!(proof_of(suite, &bits, &b, &c), None);
    }

    #[test]
    fn a_bn254_mock_proof_and_its_round_trips() {
        a_mock_proof_and_its_round_trips(Suite::Bn254, 128, (64, 32));
    }

    #[test]
    fn a_bls12_381_mock_proof_and_its_round_trips() {
        a_mock_proof_and_its_round_trips(Suite::Bls12_381, 192, (96, 48));
    }

    #[test]
    fn a_bls12_381_seal_is_its_uncompressed_points() {
        use ark_serialize::CanonicalSerialize;
        let Proof::Bls12_381(p) = mock_prove(Suite::Bls12_381, &[7u8; 68]) else { unreachable!() };
        let mut seal = Vec::new();
        p.serialize_uncompressed(&mut seal).unwrap();
        assert_eq!(seal.len(), 384);
        let read = |b: &[u8]| proof_from_seal(Suite::Bls12_381, b);
        assert_eq!(read(&seal).unwrap(), Proof::Bls12_381(p));
        assert!(read(&seal[1..]).is_err());
        let mut beyond = seal.clone();
        beyond[..48].fill(0xff);
        assert!(read(&beyond).is_err());
    }
}
