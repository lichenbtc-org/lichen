//! The statement BABE encrypts under, with SP1 (Succinct's zkVM, 6.1 to
//! 6.10): a Groth16 proof that the program of verifying key hash `vkey`
//! exited with code 0 and committed `journal` as its public values.
//! The Groth16 key is SP1's from its public ceremony (the v6.1.0 circuit,
//! as `sp1-verifier` ships it); the five public inputs are fixed by what
//! both parties know at opening: `vkey`, the SHA-256 of `journal` (its
//! top three bits cleared), exit code 0, the release's recursion root and
//! proof nonce 0. None is read from the proof.
//!
//! The proof's points travel as RISC Zero's do: a 256-byte seal
//! ([`crate::statement::proof_from_seal`]); [`seal`] takes it out of
//! SP1's encoding, checking the rest is what the inputs assume.
//!
//! A contract may instead verify under a [`Key`] of its own: the same
//! circuit's key from a setup its parties made (a holder who trusts no
//! public ceremony), with the same public inputs.

use std::sync::OnceLock;

use anyhow::{ensure, Context, Result};
use ark_bn254::{Bn254, Fr, G1Affine, G2Affine};
use ark_ec::AffineRepr;
use ark_groth16::VerifyingKey;
use sha2::{Digest, Sha256};
use sp1_verifier::{hash_public_inputs, load_ark_groth16_verifying_key_from_bytes, load_ark_public_inputs_from_bytes};
use sp1_verifier::{GROTH16_VK_BYTES, VK_ROOT_BYTES};

/// SP1's Groth16 verifying key.
pub fn verifying_key() -> VerifyingKey<Bn254> {
    static KEY: OnceLock<VerifyingKey<Bn254>> = OnceLock::new();
    KEY.get_or_init(|| load_ark_groth16_verifying_key_from_bytes(&GROTH16_VK_BYTES).expect("SP1's Groth16 key")).clone()
}

/// What a contract binds of the setup it verifies under: the SHA-256 of
/// SP1's Groth16 key and the recursion root (`GROTH16_VK_BYTES ‖
/// VK_ROOT_BYTES`), so that a build linking another SP1 release, whose
/// proofs these would not verify, refuses its contracts instead.
pub fn setup_digest() -> [u8; 32] {
    digest_of(&GROTH16_VK_BYTES)
}

fn digest_of(key: &[u8]) -> [u8; 32] {
    Sha256::new().chain_update(key).chain_update(*VK_ROOT_BYTES).finalize().into()
}

/// The length of a key of SP1's Groth16 circuit as gnark writes it: α, β
/// (G1 and G2), γ, δ (G1 and G2), the six points of the public inputs and
/// two counts of commitments, none.
const KEY_LEN: usize = 32 + 32 + 64 + 64 + 32 + 64 + 4 + 6 * 32 + 4 + 4;

/// A Groth16 key of SP1's circuit (v6.1.0) from a setup other than SP1's
/// public ceremony: a contract's own. Made only from bytes in gnark's
/// encoding (`groth16_vk.bin`) whose every point is in its group, so that
/// a key from the other party can't make a proof verify that shouldn't.
#[derive(Clone, Debug)]
pub struct Key {
    bytes: Vec<u8>,
    vk: VerifyingKey<Bn254>,
}

impl PartialEq for Key {
    fn eq(&self, other: &Key) -> bool {
        self.bytes == other.bytes
    }
}

impl Eq for Key {}

impl Key {
    pub fn from_gnark(bytes: &[u8]) -> Result<Key> {
        ensure!(bytes.len() == KEY_LEN, "an SP1 Groth16 key is {KEY_LEN} bytes, not {}", bytes.len());
        ensure!(bytes[KEY_LEN - 8..] == [0; 8], "a key with commitments, of another circuit");
        let vk = load_ark_groth16_verifying_key_from_bytes(bytes).ok().context("not a gnark Groth16 key")?;
        ensure!(vk.gamma_abc_g1.len() == 6, "a key for {} public inputs, not SP1's 5", vk.gamma_abc_g1.len().saturating_sub(1));
        let g1 = |p: &G1Affine| p.is_on_curve() && p.is_in_correct_subgroup_assuming_on_curve() && !p.is_zero();
        let g2 = |p: &G2Affine| p.is_on_curve() && p.is_in_correct_subgroup_assuming_on_curve() && !p.is_zero();
        ensure!(g1(&vk.alpha_g1) && vk.gamma_abc_g1.iter().all(g1), "a G1 point of the key not in its group");
        ensure!([vk.beta_g2, vk.gamma_g2, vk.delta_g2].iter().all(g2), "a G2 point of the key not in its group");
        Ok(Key { bytes: bytes.to_vec(), vk })
    }

    /// Its bytes, as gnark writes it.
    pub fn bytes(&self) -> &[u8] {
        &self.bytes
    }

    pub fn verifying_key(&self) -> &VerifyingKey<Bn254> {
        &self.vk
    }

    /// What a contract under it binds, as [`setup_digest`] for SP1's.
    pub fn digest(&self) -> [u8; 32] {
        digest_of(&self.bytes)
    }
}

/// The public inputs of the claim that the program `vkey` (its verifying
/// key's hash, big-endian: SP1's `vk.bytes32()`) exited with code 0
/// having committed `journal`, with nonce 0.
pub fn public_inputs(vkey: &[u8; 32], journal: &[u8]) -> [Fr; 5] {
    load_ark_public_inputs_from_bytes(vkey, &hash_public_inputs(journal), &[0; 32], &VK_ROOT_BYTES, &[0; 32])
}

/// The seal (256 bytes) of an SP1 Groth16 proof's bytes
/// (`SP1ProofWithPublicValues::bytes`: the key's 4-byte selector, the exit
/// code, the recursion root and the nonce, 32 bytes each, then the seal),
/// if those are SP1's key, 0, this release's root and 0.
pub fn seal(bytes: &[u8]) -> Result<&[u8]> {
    seal_of(bytes, &GROTH16_VK_BYTES)
}

/// [`seal`] of a proof under a contract's own key.
pub fn seal_under<'a>(bytes: &'a [u8], key: &Key) -> Result<&'a [u8]> {
    seal_of(bytes, &key.bytes)
}

fn seal_of<'a>(bytes: &'a [u8], key: &[u8]) -> Result<&'a [u8]> {
    ensure!(bytes.len() == 4 + 3 * 32 + 256, "an SP1 Groth16 proof is 356 bytes, not {}", bytes.len());
    ensure!(bytes[..4] == Sha256::digest(key)[..4], "a proof for another Groth16 key");
    ensure!(bytes[4..36] == [0; 32], "a proof of a nonzero exit code");
    ensure!(bytes[36..68] == *VK_ROOT_BYTES, "a proof of another SP1 release's recursion");
    ensure!(bytes[68..100] == [0; 32], "a proof with a nonzero nonce");
    Ok(&bytes[100..])
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::statement::{proof_from_seal, Kind};

    /// SP1 6.10.0's Groth16 proof of a Licash statement guest (its worst
    /// case), as `SP1ProofWithPublicValues::bytes` writes it; its public
    /// values (the 68-byte journal) and the guest's verifying key hash.
    const BYTES: &str = "4388a21c0000000000000000000000000000000000000000000000000000000000000000002f850ee998974d6cc00e50cd0814b098c05bfade466d28573240d057f2535200000000000000000000000000000000000000000000000000000000000000000811386e3bea84a839d67bb021ae4bf2849cdaeacf35426fd86980d21bfcd6142586885c5c3f9d4cfea49256a9978c4c78855794218b8acff59357a3f779fbbe2d4a0f46bc1ebf3eba595b6ce879771c8c6bd62e6fa03992cea5dfc8292c66a01a1167a57abf5375b5d879d4adde752b950f439943bdcced802f3aa81085aecb2e6b872c6371d0157abb4c0630cda1ccc6f79bc25d50d51488f895fe6ba1e41322f81ef8df07ef4718dc42a83d056facafe28f3d696c9a482f801f14bf22b3b9158f1b325894058505240b57012db7f42d783d4a24e23e8ae28b12006b1c1c160321c616faa39a796a6181c172c732444a67f762a0fa6c7c299e462c7a6515f2";
    const JOURNAL: &str =
        "00000000f49ba2e1ee12820f2769f95c16e6c2e6de68f5c896b32ade2ccba16d58382174295db88647d66ecebc212963a325201f2b4f5c72c8c965b6d06602963d48a8bc";
    const VKEY: &str = "0001937b175864ad6bd8f55aaf929182cb55f90f2f484f49a5a4753c17a20815";

    #[test]
    fn a_proof_verifies_for_its_program_and_journal_only() {
        let bytes = hex::decode(BYTES).unwrap();
        let proof = proof_from_seal(seal(&bytes).unwrap()).unwrap();
        let vkey: [u8; 32] = hex::decode(VKEY).unwrap().try_into().unwrap();
        let journal = hex::decode(JOURNAL).unwrap();
        assert_eq!(verifying_key().gamma_abc_g1.len(), 6);
        assert!(Kind::Sp1(vkey).verify(&journal, &proof));
        let mut other = journal.clone();
        other[67] ^= 1;
        assert!(!Kind::Sp1(vkey).verify(&other, &proof));
        let mut program = vkey;
        program[31] ^= 1;
        assert!(!Kind::Sp1(program).verify(&journal, &proof));
        assert!(!Kind::Risc0(vkey).verify(&journal, &proof));
    }

    /// The setup this build verifies under; a new `sp1-verifier` that
    /// changes it changes every contract's, and must be a decision.
    #[test]
    fn the_setup_is_sp1_6_s_public_one() {
        assert_eq!(hex::encode(setup_digest()), "b577d1e1ba2b52d635d27e2887916d1b1bbe6cde172b7d7bca51551cd031846b");
    }

    /// SP1's key is one of its circuit's keys as a contract's own would
    /// be: the same digest, the same proofs.
    #[test]
    fn a_key_of_its_own_verifies_as_sp1_s_does() {
        let key = Key::from_gnark(&GROTH16_VK_BYTES).unwrap();
        assert_eq!(key.digest(), setup_digest());
        assert_eq!(key.bytes(), *GROTH16_VK_BYTES);
        let bytes = hex::decode(BYTES).unwrap();
        let proof = proof_from_seal(seal_under(&bytes, &key).unwrap()).unwrap();
        let vkey: [u8; 32] = hex::decode(VKEY).unwrap().try_into().unwrap();
        let journal = hex::decode(JOURNAL).unwrap();
        let own = Kind::Sp1Own(vkey, std::sync::Arc::new(key));
        assert!(own.verify(&journal, &proof));
        let mut other = journal.clone();
        other[67] ^= 1;
        assert!(!own.verify(&other, &proof));
        assert_ne!(own, Kind::Sp1(vkey));
    }

    #[test]
    fn a_key_is_refused_unless_it_is_of_sp1_s_circuit_and_in_its_groups() {
        let good = GROTH16_VK_BYTES.to_vec();
        assert!(Key::from_gnark(&good[1..]).is_err());
        assert!(Key::from_gnark(&[good.as_slice(), &[0]].concat()).is_err());
        let mut commitments = good.clone();
        commitments[KEY_LEN - 1] = 1;
        assert!(Key::from_gnark(&commitments).is_err());
        // Any other x of β, γ or δ in G2 (compressed, 64 bytes each at 64,
        // 128 and 224): on no curve point, or on one outside the group.
        let mut loaded = 0;
        for at in [127, 191, 287] {
            for flip in 1..=16u8 {
                let mut bad = good.clone();
                bad[at] ^= flip;
                assert!(Key::from_gnark(&bad).is_err(), "byte {at} ^ {flip}");
                loaded += load_ark_groth16_verifying_key_from_bytes(&bad).is_ok() as u32;
            }
        }
        assert!(loaded > 0, "SP1's loader takes points outside the group, which the key refuses");
        // A proof under one key is no proof under another.
        let bytes = hex::decode(BYTES).unwrap();
        let mut other = good.clone();
        other[KEY_LEN - 9] ^= 1; // the last input point's x
        if let Ok(other) = Key::from_gnark(&other) {
            assert!(seal_under(&bytes, &other).unwrap_err().to_string().contains("another Groth16 key"));
        }
    }

    #[test]
    fn a_seal_comes_only_from_what_the_inputs_assume() {
        let bytes = hex::decode(BYTES).unwrap();
        for (i, what) in [(0, "another Groth16 key"), (35, "nonzero exit code"), (67, "another SP1 release"), (99, "nonzero nonce")] {
            let mut bad = bytes.clone();
            bad[i] ^= 1;
            assert!(seal(&bad).unwrap_err().to_string().contains(what), "{i}");
        }
        assert!(seal(&bytes[1..]).is_err());
    }
}
