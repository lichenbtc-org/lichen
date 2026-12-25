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

use ark_bls12_381::{Bls12_381, Fq, Fr, G2Affine};
use ark_ff::{BigInteger, PrimeField, UniformRand};
use anyhow::Context as _;
use ark_groth16::{Proof, VerifyingKey};
use ark_serialize::{CanonicalDeserialize, CanonicalSerialize};
use ark_std::rand::{Rng, SeedableRng};
use rand_chacha::ChaCha20Rng;
use sha2::{Digest, Sha256};

pub use crate::setup::{digits, Hash, Secret, VALUES};
#[cfg(test)]
pub use crate::setup::choose;

use crate::bls12_381::garble::{evaluate, garble, Garbled, Label, Salt};
use crate::vsss::interpolate;
use crate::bls12_381::we::{decrypt, encrypt, Msg, Setup};

pub const DIGITS: usize = crate::bls12_381::field::BITS;

/// What Alice keeps of an instance.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Instance {
    pub gc: Garbled,
    /// Each input digit's translation, for each value: its two bits' labels.
    pub table: Vec<[[Label; 2]; VALUES]>,
    pub ct: Setup,
    /// `SHA-256(msg)`: the hashlock `wrongly_challenged` opens.
    pub hmsg: Hash,
}

/// The mask on bit `k` of digit `d`'s label, for the secret of value `v`,
/// in the garbling of `salt`.
fn translate(salt: &Salt, s: &Secret, d: usize, v: usize, k: usize) -> Label {
    let mut h = blake3::Hasher::new();
    h.update(b"lichen/babe/bls12-381/input");
    h.update(salt);
    h.update(s);
    h.update(&(d as u32).to_le_bytes());
    h.update(&[v as u8, k as u8]);
    u128::from_le_bytes(h.finalize().as_bytes()[..16].try_into().unwrap())
}

/// The instance of `seed` and `secrets` (one an input digit and value),
/// for the statement `public`; and its `msg`.
pub fn instance(seed: &[u8; 32], secrets: &[[Secret; VALUES]], vk: &VerifyingKey<Bls12_381>, public: &[Fr]) -> (Instance, Msg) {
    let rng = &mut ChaCha20Rng::from_seed(*seed);
    let r = Fr::rand(rng);
    let msg: Msg = rng.gen();
    let (gc, ek) = garble(r, rng);
    assert_eq!(2 * secrets.len(), ek.0.len(), "a secret an input digit and value");
    let table = secrets
        .iter()
        .enumerate()
        .map(|(d, s)| core::array::from_fn(|v| core::array::from_fn(|k| ek.0[2 * d + k][(v >> k) & 1] ^ translate(&gc.salt, &s[v], d, v, k))))
        .collect();
    let ct = encrypt(vk, public, &msg, r);
    (Instance { gc, table, ct, hmsg: Sha256::digest(msg).into() }, msg)
}

impl Instance {
    /// The fixed circuit's shape, independent of its random secrets or
    /// statement. A committed kept instance must satisfy it before funding.
    pub fn has_shape(&self) -> bool {
        self.gc.has_shape() && self.table.len() == DIGITS
    }

    /// The circuit's input labels for `bits`, from their digits' secrets.
    pub fn labels(&self, bits: &[bool], secrets: &[Secret]) -> Vec<Label> {
        let digits = digits(bits);
        digits
            .iter()
            .zip(secrets)
            .zip(&self.table)
            .enumerate()
            .flat_map(|(d, ((v, s), t))| (0..2).map(move |k| t[*v as usize][k] ^ translate(&self.gc.salt, s, d, *v as usize, k)))
            .collect()
    }

    /// Whether `msg` opens the hashlock: a decryption that succeeded.
    pub fn is_msg(&self, msg: &Msg) -> bool {
        <Hash>::from(Sha256::digest(msg)) == self.hmsg
    }

    /// The commitment to it, its parts' lengths first, then its salt:
    /// bytes split otherwise into its parts (labels moved from the circuit
    /// to the table, field elements from `dre` to the constants) commit
    /// otherwise, so a kept instance as committed evaluates as built.
    pub fn commitment(&self) -> Hash {
        let mut h = blake3::Hasher::new();
        h.update(b"lichen/babe/bls12-381/instance");
        for n in [self.gc.ands.len(), self.table.len(), self.gc.dre.len(), self.gc.constant.len()] {
            h.update(&(n as u64).to_le_bytes());
        }
        h.update(&self.gc.salt);
        for l in self.gc.ands.iter().chain(self.table.iter().flatten().flatten()) {
            h.update(&l.to_le_bytes());
        }
        for f in self.gc.dre.iter().chain(self.gc.constant.iter().flatten()) {
            h.update(&f.into_bigint().to_bytes_le());
        }
        let mut ct = Vec::new();
        self.ct.r_delta.serialize_compressed(&mut ct).expect("serialize");
        h.update(&ct);
        h.update(&self.ct.masked);
        h.update(&self.hmsg);
        *h.finalize().as_bytes()
    }
}

impl Instance {
    /// Its bytes, as the hub sends it and Alice keeps it: the garbled
    /// circuit, its salt first, the table, the ciphertext, the hashlock.
    pub fn to_bytes(&self) -> Vec<u8> {
        let mut v = Vec::with_capacity(self.gc.size() + 64 * self.table.len() + 160);
        let put = |n: usize, v: &mut Vec<u8>| v.extend((n as u64).to_le_bytes());
        v.extend(self.gc.salt);
        put(self.gc.ands.len(), &mut v);
        for l in &self.gc.ands {
            v.extend(l.to_le_bytes());
        }
        let flat: Vec<Fq> = self.gc.dre.iter().copied().chain(self.gc.constant.iter().flatten().copied()).collect();
        put(self.gc.dre.len(), &mut v);
        put(self.gc.constant.len(), &mut v);
        flat.serialize_compressed(&mut v).expect("serialize");
        put(self.table.len(), &mut v);
        for l in self.table.iter().flatten().flatten() {
            v.extend(l.to_le_bytes());
        }
        self.ct.r_delta.serialize_compressed(&mut v).expect("serialize");
        v.extend(self.ct.masked);
        v.extend(self.hmsg);
        v
    }

    /// The instance of `b` ([`Instance::to_bytes`]), if it is one: every
    /// length checked against what is left before anything is allocated,
    /// and the fixed circuit's shape checked before it can be evaluated.
    pub fn from_bytes(b: &[u8]) -> Option<Instance> {
        struct Reader<'a>(&'a [u8]);
        impl<'a> Reader<'a> {
            fn take(&mut self, n: usize) -> Option<&'a [u8]> {
                let (h, t) = (self.0.get(..n)?, self.0.get(n..)?);
                self.0 = t;
                Some(h)
            }
            /// A count of items of `size` bytes, that many bytes left.
            fn count(&mut self, size: usize) -> Option<usize> {
                let n = usize::try_from(u64::from_le_bytes(self.take(8)?.try_into().ok()?)).ok()?;
                (n.checked_mul(size)? <= self.0.len()).then_some(n)
            }
            fn label(&mut self) -> Option<Label> {
                Some(u128::from_le_bytes(self.take(16)?.try_into().ok()?))
            }
        }
        let mut r = Reader(b);
        let salt = r.take(32)?.try_into().ok()?;
        let ands_n = r.count(16)?;
        let ands = (0..ands_n).map(|_| r.label()).collect::<Option<Vec<Label>>>()?;
        let dre_n = r.count(48)?;
        let const_n = r.count(144)?;
        // the field elements: their count, checked before ark-serialize
        // allocates that many, then each compressed (48 bytes)
        let flat_n = dre_n.checked_add(const_n.checked_mul(3)?)?;
        let flat = r.take(8 + 48 * flat_n)?;
        (flat[..8] == (flat_n as u64).to_le_bytes()).then_some(())?;
        let flat = Vec::<Fq>::deserialize_compressed(flat).ok()?;
        let (dre, rest) = (flat[..dre_n].to_vec(), &flat[dre_n..]);
        let constant = rest.chunks(3).map(|c| [c[0], c[1], c[2]]).collect();
        let table_n = r.count(32 * VALUES)?;
        let mut table = Vec::with_capacity(table_n);
        for _ in 0..table_n {
            let mut e = [[0; 2]; VALUES];
            for l in e.iter_mut().flatten() {
                *l = r.label()?;
            }
            table.push(e);
        }
        let r_delta = G2Affine::deserialize_compressed(r.take(96)?).ok()?;
        let masked = r.take(32)?.try_into().ok()?;
        let hmsg = r.take(32)?.try_into().ok()?;
        let inst = Instance { gc: Garbled { salt, ands, dre, constant }, table, ct: Setup { r_delta, masked }, hmsg };
        (r.0.is_empty() && inst.has_shape()).then_some(inst)
    }
}

/// Whether an opened instance (its seed and secrets) is the one committed.
pub fn check_opened(commitment: &Hash, seed: &[u8; 32], secrets: &[[Secret; VALUES]], vk: &VerifyingKey<Bls12_381>, public: &[Fr]) -> bool {
    instance(seed, secrets, vk, public).0.commitment() == *commitment
}

/// Kept instance `i`'s answer to a challenge on π1's `bits`: its secrets
/// interpolated from those of the `opened` instances for π1's digits and
/// the `revealed` ones, its circuit evaluated, and `msg` decrypted under
/// `proof`, if it opens the hashlock. Any failure is an error, a panic of
/// the evaluation among them.
pub fn kept_msg(inst: &Instance, i: u64, opened: &[(u64, Vec<Secret>)], revealed: &[Secret], bits: &[bool], proof: &Proof<Bls12_381>) -> anyhow::Result<Msg> {
    anyhow::ensure!(inst.has_shape(), "not of the circuit's shape");
    let secrets = interpolate(i, opened, revealed).context("its secrets don't interpolate")?;
    let msg = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
        let r_pi1 = evaluate(&inst.gc, bits, &inst.labels(bits, &secrets));
        decrypt(&inst.ct, &r_pi1, proof)
    }))
    .map_err(|_| anyhow::anyhow!("its evaluation panicked"))?;
    anyhow::ensure!(inst.is_msg(&msg), "its msg doesn't open the hashlock");
    Ok(msg)
}

/// The hub's answer to a challenge from its kept instances, each `(i,
/// bytes)` in order: the first `(k, msg)`, `k` its position among them,
/// whose `msg` opens the hashlock ([`kept_msg`]). Every kept instance is
/// tried until one opens: any failure of one (its bytes unread, not an
/// instance, [`kept_msg`]'s) counts it false, `failed` hears why, and the
/// next is tried. One true kept instance is what cut-and-choose's
/// soundness promises, however the others are broken, so None only when
/// all have failed.
pub fn answer(kept: impl IntoIterator<Item = (u64, anyhow::Result<Vec<u8>>)>, opened: &[(u64, Vec<Secret>)], revealed: &[Secret], bits: &[bool], proof: &Proof<Bls12_381>, mut failed: impl FnMut(u64, &anyhow::Error)) -> Option<(usize, Msg)> {
    for (k, (i, bytes)) in kept.into_iter().enumerate() {
        let msg = bytes.and_then(|b| Instance::from_bytes(&b).context("not an instance")).and_then(|inst| kept_msg(&inst, i, opened, revealed, bits, proof));
        match msg {
            Ok(msg) => return Some((k, msg)),
            Err(e) => failed(i, &e),
        }
    }
    None
}
