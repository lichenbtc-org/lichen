//! BABE's instances and their cut-and-choose (BABE §6.2, App. B).
//!
//! An instance is a function of its seed and its input secrets: `r` and
//! `msg` from the seed, the garbled circuit, the witness encryption of
//! `msg`, `H(msg)` for the hashlock. The hub commits to N instances by
//! hash; Alice keeps M, chosen at random; the hub opens the others (their
//! seeds and secrets), which she rebuilds and compares. All M kept are
//! false with probability at most `1 / C(N, M)`; she needs one true.
//!
//! The input secrets are not the circuit's labels: the circuit's input
//! labels are free-XOR's (`L¹ = L⁰ ⊕ Δ`), the secrets are shares
//! ([`crate::vsss`]), independent. And they are per digit, not per bit:
//! π1 is signed and revealed two bits a step (papers/lichen-babe v0.1.5
//! §8.5, as tapscript's stack needs). A translation table maps one to the
//! other: for digit `d` of value `v`, `T_{d,v,k} = H(s_{d,v}, k) ⊕
//! L_{2d+k}^{v_k}`, the labels of its two bits, so a secret revealed on
//! chain gives its digit's labels and no others.
//!
//! An instance is of one [`Suite`]. What is given an instance, a statement,
//! a proof or π1's bits of different suites refuses them.

use anyhow::{bail, ensure};
use ark_std::rand::Rng;

use crate::statement::{Proof, Statement};
use crate::{bls12_381, bn254, Suite};

/// An input secret: a share's 32 bytes.
pub type Secret = [u8; 32];

/// The values of an input digit: two of the circuit's input bits, `2d` and
/// `2d + 1`, of value `b_{2d} + 2·b_{2d+1}`.
pub const VALUES: usize = 4;

/// The circuit's input bits as digits.
pub fn digits(bits: &[bool]) -> Vec<u8> {
    bits.chunks(2).map(|c| c[0] as u8 | (c[1] as u8) << 1).collect()
}

pub type Hash = [u8; 32];

/// What an instance encrypts, the hashlock's preimage.
pub type Msg = [u8; 32];

/// What Alice keeps of an instance.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Instance {
    Bn254(bn254::setup::Instance),
    Bls12_381(bls12_381::setup::Instance),
}

macro_rules! of_either {
    ($instance:expr, $i:ident => $e:expr) => {
        match $instance {
            Instance::Bn254($i) => $e,
            Instance::Bls12_381($i) => $e,
        }
    };
}

impl Instance {
    pub fn suite(&self) -> Suite {
        match self {
            Instance::Bn254(_) => Suite::Bn254,
            Instance::Bls12_381(_) => Suite::Bls12_381,
        }
    }

    /// The fixed circuit's shape, independent of its random secrets or
    /// statement. A committed kept instance must satisfy it before funding.
    pub fn has_shape(&self) -> bool {
        of_either!(self, i => i.has_shape())
    }

    /// `SHA-256(msg)`: the hashlock `wrongly_challenged` opens.
    pub fn hmsg(&self) -> Hash {
        of_either!(self, i => i.hmsg)
    }

    /// Whether `msg` opens the hashlock: a decryption that succeeded.
    pub fn is_msg(&self, msg: &Msg) -> bool {
        of_either!(self, i => i.is_msg(msg))
    }

    /// The commitment to it.
    pub fn commitment(&self) -> Hash {
        of_either!(self, i => i.commitment())
    }

    /// Its bytes, as the hub sends it and Alice keeps it.
    pub fn to_bytes(&self) -> Vec<u8> {
        of_either!(self, i => i.to_bytes())
    }

    /// The `suite`'s instance of `b` ([`Instance::to_bytes`]), if it is one
    /// of the fixed circuit's shape.
    pub fn from_bytes(suite: Suite, b: &[u8]) -> Option<Instance> {
        match suite {
            Suite::Bn254 => bn254::setup::Instance::from_bytes(b).map(Instance::Bn254),
            Suite::Bls12_381 => bls12_381::setup::Instance::from_bytes(b).map(Instance::Bls12_381),
        }
    }
}

/// The instance of `seed` and `secrets` (one an input digit and value of
/// the statement's suite), for `statement`; and its `msg`. Panics on any
/// other number of secrets.
pub fn instance(seed: &[u8; 32], secrets: &[[Secret; VALUES]], statement: &Statement) -> (Instance, Msg) {
    match statement {
        Statement::Bn254(s) => {
            let (i, msg) = bn254::setup::instance(seed, secrets, &s.vk, &s.public);
            (Instance::Bn254(i), msg)
        }
        Statement::Bls12_381(s) => {
            let (i, msg) = bls12_381::setup::instance(seed, secrets, &s.vk, &s.public);
            (Instance::Bls12_381(i), msg)
        }
    }
}

/// Whether an opened instance (its seed and secrets) is the one committed.
pub fn check_opened(commitment: &Hash, seed: &[u8; 32], secrets: &[[Secret; VALUES]], statement: &Statement) -> bool {
    secrets.len() == statement.suite().digits()
        && match statement {
            Statement::Bn254(s) => bn254::setup::check_opened(commitment, seed, secrets, &s.vk, &s.public),
            Statement::Bls12_381(s) => bls12_381::setup::check_opened(commitment, seed, secrets, &s.vk, &s.public),
        }
}

/// Kept instance `i`'s answer to a challenge on π1's `bits`: its secrets
/// interpolated from those of the `opened` instances for π1's digits and
/// the `revealed` ones, its circuit evaluated, and `msg` decrypted under
/// `proof`, if it opens the hashlock. Any failure is an error, a panic of
/// the evaluation among them.
pub fn kept_msg(inst: &Instance, i: u64, opened: &[(u64, Vec<Secret>)], revealed: &[Secret], bits: &[bool], proof: &Proof) -> anyhow::Result<Msg> {
    ensure!(bits.len() == inst.suite().input_bits(), "π1's bits are not of the instance's suite");
    match (inst, proof) {
        (Instance::Bn254(inst), Proof::Bn254(proof)) => bn254::setup::kept_msg(inst, i, opened, revealed, bits, proof),
        (Instance::Bls12_381(inst), Proof::Bls12_381(proof)) => bls12_381::setup::kept_msg(inst, i, opened, revealed, bits, proof),
        _ => bail!("a proof of another suite than the instance"),
    }
}

/// The hub's answer to a challenge from its kept instances, each `(i,
/// bytes)` in order, read as instances of `proof`'s suite: the first `(k,
/// msg)`, `k` its position among them, whose `msg` opens the hashlock
/// ([`kept_msg`]). Every kept instance is tried until one opens: any
/// failure of one (its bytes unread, not an instance, [`kept_msg`]'s)
/// counts it false, `failed` hears why, and the next is tried. One true
/// kept instance is what cut-and-choose's soundness promises, however the
/// others are broken, so None only when all have failed, or when `bits` are
/// not of `proof`'s suite.
pub fn answer(kept: impl IntoIterator<Item = (u64, anyhow::Result<Vec<u8>>)>, opened: &[(u64, Vec<Secret>)], revealed: &[Secret], bits: &[bool], proof: &Proof, failed: impl FnMut(u64, &anyhow::Error)) -> Option<(usize, Msg)> {
    if bits.len() != proof.suite().input_bits() {
        return None;
    }
    match proof {
        Proof::Bn254(proof) => bn254::setup::answer(kept, opened, revealed, bits, proof, failed),
        Proof::Bls12_381(proof) => bls12_381::setup::answer(kept, opened, revealed, bits, proof, failed),
    }
}

/// The M instances of N Alice keeps, chosen at random: indices, sorted.
pub fn choose<R: Rng>(n: usize, m: usize, rng: &mut R) -> Vec<usize> {
    let mut all: Vec<usize> = (0..n).collect();
    for i in 0..m {
        let j = rng.gen_range(i..n);
        all.swap(i, j);
    }
    let mut kept = all[..m].to_vec();
    kept.sort();
    kept
}

/// `f` on `0..n`, across the machine's cores (instances are built and
/// rebuilt this way: each takes seconds).
pub fn par<T: Send>(n: usize, f: impl Fn(usize) -> T + Sync) -> Vec<T> {
    let cores = std::thread::available_parallelism().map_or(1, |c| c.get());
    let per = n.div_ceil(cores).max(1);
    let mut out: Vec<Option<T>> = (0..n).map(|_| None).collect();
    std::thread::scope(|s| {
        for (c, chunk) in out.chunks_mut(per).enumerate() {
            let f = &f;
            s.spawn(move || {
                for (k, slot) in chunk.iter_mut().enumerate() {
                    *slot = Some(f(c * per + k));
                }
            });
        }
    });
    out.into_iter().map(|t| t.expect("every slot filled")).collect()
}
