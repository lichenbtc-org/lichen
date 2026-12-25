//! BABE's garbled circuit for `π ↦ r·π` (§5.6, Construction 2), `r`
//! hard-coded, on BLS12-381's G1.
//!
//! `r` is garbled as the integer `h_eff·s`, `s = r/h_eff` mod G1's order
//! and `h_eff = 1 − z` its effective cofactor: 319 bits, `r·π` for π in
//! G1, and for any other point of the curve `r` times its G1 part
//! ([`g1_part`]), so no subgroup check is needed in gates.
//!
//! - **The Boolean part** ([`crate::bls12_381::gadget`]), garbled privacy-free
//!   (π is public, Lamport-signed on chain): free XOR and NOT, one
//!   ciphertext an AND (Zahur, Rosulek, Evans 2015, privacy-free half
//!   gates). The evaluator knows every wire's value; only the labels are
//!   secret, so that she holds one label of each output, not both.
//! - **The DRE** (Theorem 4, Remark 4): for output bit `k` (`u_k`), point
//!   `i` (`r_i·π + ρ_i`) and coordinate `j`, the evaluator learns
//!   `t_ijk = D_ijk·u_k + s_ijk`. The shift `s_ijk` is a hash of the
//!   0-label, so one ciphertext `c_ijk = D_ijk + H(L⁰) − H(L¹)` serves
//!   both labels: `H(L^u) + u·c`. The constant feature's term is public,
//!   `D_ij0 − Σ_k s_ijk`, so the `s` cancel in the sum. Entries that are
//!   zero for every `r_i` (Lemma 5's zeros) are left out: `n(8n + 3)`
//!   field elements for equal widths, here 319 × (8 × 381 + 3).
//! - **Decoding**: `Q_i = (Σ_k t_ijk)_j`, Jacobian, is `λ_i`-randomized
//!   `r_i·π + ρ_i`; `Σ 2^i Q_i = h_eff·s·π` as `Σ 2^i ρ_i = O`. The
//!   masks are of the whole curve, as π may be.
//! - **The hashes**: BLAKE3 over this suite's tag, then the garbling's
//!   [`Salt`], then the label and its place. A garbling shares no hash
//!   input with another, of this opening or of any, nor with BN254's.
//!
//! The input labels are the encoding key `ek`: under BABE, the Lamport
//! key whose signature on π1 is its encoding (§6.1.3).

use ark_bls12_381::{Config, Fq, Fr, G1Affine, G1Projective};
use ark_ec::bls12::Bls12Config;
use ark_ec::{AffineRepr, CurveGroup};
use ark_ff::{AdditiveGroup, BigInteger, Field, PrimeField, UniformRand, Zero};
use ark_std::rand::Rng;

use crate::circuit::Gate;
use crate::bls12_381::field::BITS;
use crate::bls12_381::gadget::{circuit, BLOCKS, OUTPUTS};

pub type Label = u128;

/// `1 − z`, G1's effective cofactor: what `clear_cofactor` multiplies by.
const H_EFF: u64 = {
    assert!(Config::X_IS_NEGATIVE && Config::X.len() == 1);
    1 + Config::X[0]
};

/// The bits of the integer scalar `h_eff·s`: the DRE's rows.
const SCALARS: usize = Fr::MODULUS_BIT_SIZE as usize + H_EFF.ilog2() as usize + 1;

/// The G1 part of a point of the curve (a point of G1 itself): what the
/// garbled circuit's output depends on.
pub fn g1_part(p: &G1Affine) -> G1Affine {
    let inverse = Fr::from(H_EFF).inverse().expect("h_eff is below G1's order");
    (p.clear_cofactor() * inverse).into_affine()
}

/// The integer `h_eff·s`, `s = r/h_eff` in Fr, little-endian.
fn scalar_bits(r: Fr) -> Vec<bool> {
    let s = r / Fr::from(H_EFF);
    let (low, high) = s.into_bigint().mul(&H_EFF.into());
    let mut bits = low.to_bits_le();
    bits.extend(high.to_bits_le());
    assert!(!bits[SCALARS..].contains(&true));
    bits.truncate(SCALARS);
    bits
}

/// A finite point of the whole curve: arkworks' `rand` clears the cofactor.
fn sample_point(rng: &mut impl Rng) -> G1Projective {
    loop {
        if let Some(p) = G1Affine::get_point_from_x_unchecked(Fq::rand(rng), rng.gen()) {
            return p.into();
        }
    }
}

/// The feature blocks (1 to 5: x, y, x², y², xy) each Jacobian
/// coordinate's row of `C(δ, ϕ)` reads (Lemma 5), besides the constant.
const ROWS: [&[usize]; 3] = [&[1, 2, 3], &[2, 3, 4, 5], &[1]];

/// A garbling's own: uniform, so that no two garblings, of one opening or
/// of two, hash the same input, whatever labels they share.
pub type Salt = [u8; 32];

/// What the evaluator keeps: the salt every hash of this garbling takes,
/// the AND gates' ciphertexts, the DRE's, and the constant terms.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Garbled {
    pub salt: Salt,
    pub ands: Vec<Label>,
    pub dre: Vec<Fq>,
    pub constant: Vec<[Fq; 3]>,
}

/// The encoding key: each input bit's labels, for 0 and for 1.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Encoding(pub Vec<[Label; 2]>);

impl Encoding {
    /// The labels of `input`: what the garbler reveals for it.
    #[cfg_attr(not(test), allow(dead_code))]
    pub fn encode(&self, input: &[bool]) -> Vec<Label> {
        self.0.iter().zip(input).map(|(l, b)| l[*b as usize]).collect()
    }
}

impl Garbled {
    /// Whether every ciphertext the fixed circuit evaluates is present.
    /// Commitments bind lengths, but do not prove this shape.
    pub(crate) fn has_shape(&self) -> bool {
        static ANDS: std::sync::OnceLock<usize> = std::sync::OnceLock::new();
        self.ands.len() == *ANDS.get_or_init(|| circuit().ands())
            && self.dre.len() == SCALARS * BITS * ROWS.iter().map(|row| row.len()).sum::<usize>()
            && self.constant.len() == SCALARS
    }

    /// Its size serialized: the salt, 16 bytes a label, 48 a field
    /// element.
    pub fn size(&self) -> usize {
        self.salt.len() + 16 * self.ands.len() + 48 * (self.dre.len() + 3 * self.constant.len())
    }
}

fn hash(salt: &Salt, l: Label, gate: usize) -> Label {
    let mut h = blake3::Hasher::new();
    h.update(b"lichen/babe/bls12-381/and");
    h.update(salt);
    h.update(&l.to_le_bytes());
    h.update(&(gate as u64).to_le_bytes());
    u128::from_le_bytes(h.finalize().as_bytes()[..16].try_into().unwrap())
}

/// 96 bytes as a little-endian integer, reduced: each half reduced, the
/// high one times 2^384, which costs a few multiplications where
/// arkworks' reduction of the whole costs one a byte past the field's 48.
fn reduce(wide: &[u8; 96]) -> Fq {
    static HIGH: std::sync::OnceLock<Fq> = std::sync::OnceLock::new();
    let high = HIGH.get_or_init(|| Fq::from(2u64).pow([384]));
    Fq::from_le_bytes_mod_order(&wide[..48]) + Fq::from_le_bytes_mod_order(&wide[48..]) * high
}

/// The shift a label gives entry (i, j) of output `k`: 96 bytes reduced,
/// twice the field's width, so uniform in Fq but for 2^-389.
fn shift(salt: &Salt, l: Label, k: usize, i: usize, j: usize) -> Fq {
    let mut h = blake3::Hasher::new();
    h.update(b"lichen/babe/bls12-381/dre");
    h.update(salt);
    h.update(&l.to_le_bytes());
    h.update(&[(k as u32).to_le_bytes(), (i as u32).to_le_bytes()].concat());
    h.update(&[j as u8]);
    let mut wide = [0u8; 96];
    h.finalize_xof().fill(&mut wide);
    reduce(&wide)
}

/// `C(δ, ϕ)` (Lemma 5): `C·u(π)` is a Jacobian `ϕ + δπ` when
/// `x(ϕ) ≠ x(π)`, `u = (1, x, y, x², y², xy)`.
fn coeffs(delta: bool, phi: &G1Affine) -> [[Fq; 1 + BLOCKS]; 3] {
    let (x, y) = (phi.x, phi.y);
    let z = Fq::zero();
    if delta {
        let (x2, three) = (x * x, Fq::from(3u64));
        [
            [Fq::from(8u64), x2, -y.double(), x, z, z],
            [Fq::from(12u64) * y, z, -(y * y + Fq::from(12u64)), three * x * y, y, -three * x2],
            [-x, Fq::from(1u64), z, z, z, z],
        ]
    } else {
        [[x, z, z, z, z, z], [y, z, z, z, z, z], [Fq::from(1u64), z, z, z, z, z]]
    }
}

/// `ρ_0, …, ρ_{n−1}`, nonzero points of the whole curve, uniform subject
/// to `Σ 2^i ρ_i = O`.
fn masks<R: Rng>(rng: &mut R) -> Vec<G1Affine> {
    loop {
        let mut rho = Vec::with_capacity(SCALARS);
        rho.push(G1Projective::zero());
        rho.extend((1..SCALARS).map(|_| sample_point(rng)));
        let sum = rho[1..].iter().rev().fold(G1Projective::zero(), |acc, p| acc.double() + p).double();
        rho[0] = -sum;
        if rho.iter().all(|p| !p.is_zero()) {
            return G1Projective::normalize_batch(&rho);
        }
    }
}

/// Garbles `π ↦ r·π`.
pub fn garble<R: Rng>(r: Fr, rng: &mut R) -> (Garbled, Encoding) {
    let c = circuit();
    let salt: Salt = rng.gen();
    let delta: Label = rng.gen();
    let mut zero: Vec<Label> = Vec::with_capacity(c.inputs + c.gates.len());
    zero.extend((0..c.inputs).map(|_| rng.gen::<Label>()));
    let mut ands = Vec::with_capacity(c.ands());
    for (g, gate) in c.gates.iter().enumerate() {
        let l = match *gate {
            Gate::Xor(a, b) => zero[a as usize] ^ zero[b as usize],
            Gate::Not(a) => zero[a as usize] ^ delta,
            Gate::And(a, b) => {
                let a0 = zero[a as usize];
                let h0 = hash(&salt, a0, g);
                ands.push(h0 ^ hash(&salt, a0 ^ delta, g) ^ zero[b as usize]);
                h0
            }
        };
        zero.push(l);
    }
    let out: Vec<Label> = c.outputs.iter().map(|w| zero[*w as usize]).collect();

    let r = scalar_bits(r);
    let rho = masks(rng);
    let mut dre = Vec::with_capacity(SCALARS * (8 * BITS + 3));
    let mut constant = Vec::with_capacity(SCALARS);
    for (i, phi) in rho.iter().enumerate() {
        let cf = coeffs(r[i], phi);
        let lambda = loop {
            let l = Fq::rand(rng);
            if !l.is_zero() {
                break l;
            }
        };
        let scale = [lambda.square(), lambda.square() * lambda, lambda];
        let mut terms = [Fq::zero(); 3];
        for j in 0..3 {
            let mut term = scale[j] * cf[j][0];
            for &blk in ROWS[j] {
                // D_ijk = λ-scaled C[j][blk] · 2^t
                let mut d = scale[j] * cf[j][blk];
                for t in 0..BITS {
                    let k = (blk - 1) * BITS + t;
                    let s = shift(&salt, out[k], k, i, j);
                    dre.push(d + s - shift(&salt, out[k] ^ delta, k, i, j));
                    term -= s;
                    d.double_in_place();
                }
            }
            terms[j] = term;
        }
        constant.push(terms);
    }
    let ek = Encoding(zero[..c.inputs].iter().map(|l| [*l, l ^ delta]).collect());
    (Garbled { salt, ands, dre, constant }, ek)
}

/// Evaluates on `input` (π's bits, [`crate::bls12_381::gadget::input`]) and its
/// labels: `r` times π's G1 part ([`g1_part`]), or `r·g` if π isn't a
/// point of the curve.
pub fn evaluate(gc: &Garbled, input: &[bool], labels: &[Label]) -> G1Projective {
    let c = circuit();
    let v = c.values(input);
    let mut label: Vec<Label> = Vec::with_capacity(v.len());
    label.extend_from_slice(labels);
    let mut ands = gc.ands.iter();
    for (g, gate) in c.gates.iter().enumerate() {
        let l = match *gate {
            Gate::Xor(a, b) => label[a as usize] ^ label[b as usize],
            Gate::Not(a) => label[a as usize],
            Gate::And(a, b) => {
                let t = ands.next().expect("an AND's ciphertext");
                let h = hash(&gc.salt, label[a as usize], g);
                if v[a as usize] {
                    h ^ t ^ label[b as usize]
                } else {
                    h
                }
            }
        };
        label.push(l);
    }
    let out: Vec<(bool, Label)> = c.outputs.iter().map(|w| (v[*w as usize], label[*w as usize])).collect();
    assert_eq!(out.len(), OUTPUTS);

    let mut dre = gc.dre.iter();
    let mut q = Vec::with_capacity(SCALARS);
    for (i, terms) in gc.constant.iter().enumerate() {
        let mut xyz = *terms;
        for (j, sum) in xyz.iter_mut().enumerate() {
            for &blk in ROWS[j] {
                for t in 0..BITS {
                    let k = (blk - 1) * BITS + t;
                    let (u, l) = out[k];
                    let cipher = dre.next().expect("a DRE entry");
                    *sum += shift(&gc.salt, l, k, i, j);
                    if u {
                        *sum += cipher;
                    }
                }
            }
        }
        q.push(G1Projective::new_unchecked(xyz[0], xyz[1], xyz[2]));
    }
    q.iter().rev().fold(G1Projective::zero(), |acc, p| acc.double() + p)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::bls12_381::gadget::input;
    use crate::bls12_381::proof::{mock, mock_prove, pi1_from_bits, proof_from_seal, proof_of, pi23_to_bytes, verify, Statement};
    use crate::bls12_381::{field, setup, we};
    use ark_ff::BigInt;
    use ark_serialize::CanonicalSerialize;
    use rand_chacha::ChaCha20Rng;
    use rand_core::SeedableRng;
    use std::time::Instant;

    /// (0, 2), a point of order 3.
    fn torsion() -> G1Affine {
        G1Affine::new_unchecked(Fq::from(0u64), Fq::from(2u64))
    }

    #[test]
    fn coeffs_add_points() {
        let rng = &mut ark_std::test_rng();
        for delta in [false, true] {
            let phi: G1Affine = G1Projective::rand(rng).into();
            let pi: G1Affine = G1Projective::rand(rng).into();
            let cf = coeffs(delta, &phi);
            let u = [Fq::from(1u64), pi.x, pi.y, pi.x * pi.x, pi.y * pi.y, pi.x * pi.y];
            let row = |j: usize| cf[j].iter().zip(&u).map(|(a, b)| *a * b).sum::<Fq>();
            let got = G1Projective::new_unchecked(row(0), row(1), row(2));
            assert_eq!(got, if delta { phi + pi } else { phi.into_group() });
        }
    }

    #[test]
    fn r_times_pi() {
        let rng = &mut ark_std::test_rng();
        let r = Fr::rand(rng);
        let t = Instant::now();
        let (gc, ek) = garble(r, rng);
        let garbling = t.elapsed();
        println!(
            "garbled in {:.2?}: {} AND ciphertexts, {} DRE entries, {:.2} MiB",
            garbling,
            gc.ands.len(),
            gc.dre.len(),
            gc.size() as f64 / (1 << 20) as f64
        );
        assert_eq!(gc.dre.len() + 3 * gc.constant.len(), SCALARS * (8 * BITS + 3));
        let pi: G1Affine = G1Projective::rand(rng).into();
        let x = input(&pi);
        let t = Instant::now();
        let out = evaluate(&gc, &x, &ek.encode(&x));
        println!("evaluated in {:.2?}", t.elapsed());
        assert_eq!(out, pi * r);
        // not a point: r·g
        let mut bad = x.clone();
        bad[BITS] ^= true;
        assert_eq!(evaluate(&gc, &bad, &ek.encode(&bad)), G1Affine::generator() * r);
        // a wrong label: garbage, not r·π
        let mut labels = ek.encode(&x);
        labels[3] ^= 1;
        assert_ne!(evaluate(&gc, &x, &labels), pi * r);
    }

    #[test]
    fn a_shift_is_its_96_bytes_reduced() {
        let rng = &mut ChaCha20Rng::seed_from_u64(3);
        let mut wides = vec![[0u8; 96], [0xff; 96]];
        wides.extend((0..64).map(|_| core::array::from_fn(|_| rng.gen())));
        for wide in wides {
            assert_eq!(reduce(&wide), Fq::from_le_bytes_mod_order(&wide));
        }
    }

    #[test]
    fn a_garbling_hashes_under_its_own_salt() {
        let r = Fr::rand(&mut ark_std::test_rng());
        let (mut gc, ek) = garble(r, &mut ChaCha20Rng::seed_from_u64(1));
        let (other, _) = garble(r, &mut ChaCha20Rng::seed_from_u64(2));
        assert_ne!(gc.salt, other.salt);
        let pi: G1Affine = G1Projective::rand(&mut ark_std::test_rng()).into();
        let x = input(&pi);
        assert_eq!(evaluate(&gc, &x, &ek.encode(&x)), pi * r);
        gc.salt[0] ^= 1;
        assert_ne!(evaluate(&gc, &x, &ek.encode(&x)), pi * r);
    }

    #[test]
    fn integer_lift_is_exact_and_preserves_the_we_scalar() {
        let rng = &mut ChaCha20Rng::seed_from_u64(18);
        let h = Fr::from(H_EFF);
        assert_eq!(SCALARS, 319);
        assert!(scalar_bits(-h)[318]);
        let one = Fr::from(1u64);
        for s in [Fr::from(0u64), one, -one, one / h, -one / h].into_iter().chain((0..32).map(|_| Fr::rand(rng))) {
            let r = h * s;
            let bits = scalar_bits(r);
            assert_eq!(bits.len(), SCALARS);
            let wide = BigInt::<5>::from_bits_le(&bits);
            let expected = BigInt::<5>::from_bits_le(&s.into_bigint().to_bits_le());
            assert_eq!(wide, expected.mul_low(&H_EFF.into()));
            assert_eq!(Fr::from_le_bytes_mod_order(&wide.to_bytes_le()), r);
        }
    }

    #[test]
    fn masks_cover_the_curve_and_cancel() {
        let rng = &mut ChaCha20Rng::seed_from_u64(19);
        let masks = masks(rng);
        assert_eq!(masks.len(), SCALARS);
        assert!(masks.iter().all(|p| p.is_on_curve() && !p.is_zero()));
        assert!(masks.iter().any(|p| !p.is_in_correct_subgroup_assuming_on_curve()));
        let sum = masks.iter().rev().fold(G1Projective::zero(), |acc, p| acc.double() + p);
        assert!(sum.is_zero());
    }

    #[test]
    fn garbling_preserves_the_proof_point_and_removes_torsion() {
        let journal = [7u8; 68];
        let Statement { vk, public } = mock(&journal);
        let proof = mock_prove(&journal);
        let rng = &mut ChaCha20Rng::seed_from_u64(20);
        let r = -Fr::from(H_EFF);
        let (gc, ek) = garble(r, rng);
        let eval = |bits: &[bool]| evaluate(&gc, bits, &ek.encode(bits));
        let valid = eval(&input(&proof.a));
        assert_eq!(valid, proof.a * r);
        let msg = rng.gen();
        let ct = we::encrypt(&vk, &public, &msg, r);
        assert_eq!(we::decrypt(&ct, &valid, &proof), msg);

        let torsion = torsion();
        assert!(torsion.is_on_curve() && !torsion.is_in_correct_subgroup_assuming_on_curve());
        let mixed = (proof.a + torsion).into_affine();
        assert_eq!(eval(&input(&mixed)), valid);
        assert!(eval(&input(&torsion)).is_zero());
        let mut seal = Vec::new();
        proof.serialize_uncompressed(&mut seal).unwrap();
        assert_eq!(proof_from_seal(&seal).unwrap(), proof);
        mixed.serialize_uncompressed(&mut seal[..96]).unwrap();
        assert!(proof_from_seal(&seal).is_err());

        let mut noncanonical = input(&torsion);
        noncanonical[..field::BITS].copy_from_slice(&Fq::MODULUS.to_bits_le()[..field::BITS]);
        assert_eq!(eval(&noncanonical), G1Affine::generator() * r);
        assert_eq!(pi1_from_bits(&noncanonical), None);
    }

    #[test]
    fn the_native_pi1_is_what_the_gates_compute() {
        let journal = [7u8; 68];
        let proof = mock_prove(&journal);
        let rng = &mut ChaCha20Rng::seed_from_u64(22);
        let r = Fr::rand(rng);
        let (gc, ek) = garble(r, rng);

        let in_g1: G1Affine = G1Projective::rand(rng).into();
        let outside = sample_point(rng).into_affine();
        assert!(!outside.is_in_correct_subgroup_assuming_on_curve());
        let mixed = (proof.a + torsion()).into_affine();
        for p in [in_g1, outside, mixed, torsion()] {
            let bits = input(&p);
            let native = pi1_from_bits(&bits).unwrap();
            assert!(native.is_in_correct_subgroup_assuming_on_curve());
            assert_eq!(evaluate(&gc, &bits, &ek.encode(&bits)), native * r);
        }
        assert_eq!(pi1_from_bits(&input(&in_g1)), Some(in_g1));
        assert_eq!(pi1_from_bits(&input(&torsion())), Some(G1Affine::zero()));

        let (b, c) = pi23_to_bytes(&proof);
        let read = proof_of(&input(&mixed), &b, &c).unwrap();
        assert_eq!(read, proof);
        assert!(verify(&mock(&journal), &read));
    }

    #[test]
    fn kept_instance_fits_and_rejects_the_previous_shape() {
        let journal = [7u8; 68];
        let Statement { vk, public } = mock(&journal);
        let shares = vec![[[0; 32]; setup::VALUES]; setup::DIGITS];
        let seed = [21; 32];
        let (mut instance, _) = setup::instance(&seed, &shares, &vk, &public);
        let commitment = instance.commitment();
        assert!(setup::check_opened(&commitment, &seed, &shares, &vk, &public));
        let bytes = instance.to_bytes();
        println!("an instance: {} bytes, {} AND ciphertexts, {} DRE entries", bytes.len(), instance.gc.ands.len(), instance.gc.dre.len());
        assert!(bytes.len() <= 64 * 1024 * 1024);
        assert_eq!(setup::Instance::from_bytes(&bytes).unwrap().commitment(), commitment);
        drop(bytes);
        let old_rows = Fr::MODULUS_BIT_SIZE as usize;
        instance.gc.constant.truncate(old_rows);
        instance.gc.dre.truncate(old_rows * 8 * field::BITS);
        assert!(!instance.has_shape());
        assert!(setup::Instance::from_bytes(&instance.to_bytes()).is_none());
    }

    /// A recorded disagreement, kept from BN254 and listed for the audit: on
    /// bits that are no canonical point of the curve the gates compute r·g,
    /// while natively (0, 0) reads as the identity and the others as nothing.
    #[test]
    fn a_recorded_disagreement_kept_from_bn254_for_the_audit_no_point_reads_as_none_or_identity_and_garbles_as_g() {
        let journal = [7u8; 68];
        let proof = mock_prove(&journal);
        let (b, c) = pi23_to_bytes(&proof);
        let rng = &mut ChaCha20Rng::seed_from_u64(24);
        let r = Fr::rand(rng);
        let (gc, ek) = garble(r, rng);
        let eval = |bits: &[bool]| evaluate(&gc, bits, &ek.encode(bits));
        let r_g = G1Affine::generator() * r;

        let zeros = vec![false; 2 * field::BITS];
        assert_eq!(pi1_from_bits(&zeros), Some(G1Affine::zero()));
        let read = proof_of(&zeros, &b, &c).unwrap();
        assert_eq!(read, ark_groth16::Proof { a: G1Affine::zero(), ..proof.clone() });
        assert!(!verify(&mock(&journal), &read));
        assert_eq!(eval(&zeros), r_g);

        let above = |n: u64| {
            let mut v = Fq::MODULUS;
            assert!(!v.add_with_carry(&n.into()));
            v.to_bits_le()[..field::BITS].to_vec()
        };
        let (zero, two, g) = (field::bits(Fq::from(0u64)), field::bits(Fq::from(2u64)), G1Affine::generator());
        for (what, x, y) in [
            ("x = p, (0, 2) mod p", above(0), two),
            ("x = p + 1", above(1), field::bits(g.y)),
            ("y = p + 2, (0, 2) mod p", zero, above(2)),
            ("canonical, off the curve", field::bits(g.x), field::bits(g.y + Fq::from(1u64))),
        ] {
            let bits = [x, y].concat();
            assert_eq!(pi1_from_bits(&bits), None, "{what}");
            assert_eq!(proof_of(&bits, &b, &c), None, "{what}");
            assert_eq!(eval(&bits), r_g, "{what}");
        }
    }

    /// `p` times `k` by double-and-add: arkworks' projective multiplication
    /// (GLV) is right in G1 only.
    fn times(p: G1Affine, k: &[u64]) -> G1Affine {
        p.mul_bigint(k).into_affine()
    }

    /// `h_eff·r` kills the whole curve, so `g1_part` is the G1 half of a
    /// point's one split into G1 and cofactor parts, and the gates compute on
    /// it, whatever small order the other half has.
    #[test]
    fn the_gates_drop_every_cofactor_component() {
        let rng = &mut ChaCha20Rng::seed_from_u64(23);
        let order = Fr::MODULUS;
        for _ in 0..64 {
            let p = sample_point(rng).into_affine();
            assert!(times(times(p, &[H_EFF]), order.as_ref()).is_zero());
            let part = g1_part(&p);
            assert!(part.is_on_curve() && times(part, order.as_ref()).is_zero());
            let cofactor = (p - part).into_affine();
            assert!(!cofactor.is_zero() && times(cofactor, &[H_EFF]).is_zero());
        }

        let mut components = Vec::new();
        for q in [3, 11, 10177, 859267, 52437899] {
            assert_eq!(H_EFF % q, 0);
            let t = loop {
                let t = times(times(sample_point(rng).into_affine(), order.as_ref()), &[H_EFF / q]);
                if !t.is_zero() {
                    break t;
                }
            };
            assert!(times(t, &[q]).is_zero());
            components.push(t);
        }
        components.push(times(sample_point(rng).into_affine(), order.as_ref()));

        let r = Fr::rand(rng);
        let (gc, ek) = garble(r, rng);
        let g: G1Affine = G1Projective::rand(rng).into();
        for t in components {
            assert!(!t.is_zero());
            let p = (g + t).into_affine();
            assert!(!p.is_in_correct_subgroup_assuming_on_curve());
            assert_eq!(g1_part(&p), g);
            let bits = input(&p);
            assert_eq!(evaluate(&gc, &bits, &ek.encode(&bits)), g1_part(&p) * r);
        }
    }

    /// `C(δ, ϕ)·u(π)`: the triple the gate of a bit δ gives for a mask ϕ.
    fn gate(delta: bool, phi: &G1Affine, pi: &G1Affine) -> [Fq; 3] {
        let u = [Fq::from(1u64), pi.x, pi.y, pi.x * pi.x, pi.y * pi.y, pi.x * pi.y];
        coeffs(delta, phi).map(|row| row.iter().zip(&u).map(|(a, b)| *a * b).sum())
    }

    /// The gate adds any two points of the curve of different x, whatever
    /// their orders: nothing is assumed of the mask's subgroup or the input's
    /// (docs/BABE_COFACTOR_LEMMAS.md, Lemma B (a)).
    #[test]
    fn coeffs_add_points_of_the_whole_curve() {
        let rng = &mut ChaCha20Rng::seed_from_u64(25);
        let order = Fr::MODULUS;
        let eleven = loop {
            let t = times(times(sample_point(rng).into_affine(), order.as_ref()), &[H_EFF / 11]);
            if !t.is_zero() {
                break t;
            }
        };
        assert!(times(eleven, &[11]).is_zero());
        let g: G1Affine = G1Projective::rand(rng).into();
        let outside = [sample_point(rng).into_affine(), sample_point(rng).into_affine()];
        assert!(outside.iter().all(|p| !p.is_in_correct_subgroup_assuming_on_curve()));
        let points = [outside[0], outside[1], torsion(), -torsion(), eleven, g, (g + torsion()).into_affine()];
        let mut pairs = 0;
        for phi in &points {
            for pi in points.iter().filter(|pi| pi.x != phi.x) {
                let [x, y, z] = gate(true, phi, pi);
                assert_eq!(z, pi.x - phi.x);
                assert_eq!(G1Projective::new_unchecked(x, y, z), *phi + *pi);
                pairs += 1;
            }
            assert_eq!(gate(false, phi, &g), [phi.x, phi.y, Fq::from(1u64)]);
        }
        assert_eq!(pairs, points.len() * points.len() - points.len() - 2);
    }

    /// At π = −ϕ the gate gives ((2y)², (2y)³, 0), a Jacobian identity: the
    /// sum (Lemma B (b)).
    #[test]
    fn the_gate_at_minus_the_mask_is_the_identity() {
        let rng = &mut ChaCha20Rng::seed_from_u64(26);
        let g: G1Affine = G1Projective::rand(rng).into();
        for phi in [sample_point(rng).into_affine(), torsion(), g] {
            let d = phi.y.double();
            let [x, y, z] = gate(true, &phi, &-phi);
            assert_eq!([x, y, z], [d.square(), d.square() * d, Fq::zero()]);
            assert!(!x.is_zero() && G1Projective::new_unchecked(x, y, z).is_zero());
            assert!((phi + (-phi)).is_zero());
        }
    }

    /// At π = ϕ the gate gives (0, 0, 0), which reads as the identity where
    /// the sum is 2ϕ: the gate's one exceptional input (Lemma B (c)).
    #[test]
    fn the_gate_at_the_mask_is_all_zero_where_the_sum_is_its_double() {
        let rng = &mut ChaCha20Rng::seed_from_u64(27);
        let g: G1Affine = G1Projective::rand(rng).into();
        let zero = Fq::zero();
        assert!(G1Projective::new_unchecked(zero, zero, zero).is_zero());
        for phi in [sample_point(rng).into_affine(), torsion(), g] {
            assert_eq!(gate(true, &phi, &phi), [zero; 3]);
            assert!(!(phi + phi).is_zero());
        }
    }

    /// Recorded for the audit: evaluating at a mask. `garble` draws its
    /// salt, δ, the input labels, then the masks, so a clone of its rng
    /// replays them (the last check fails for any other points). At minus
    /// the mask of a 1 bit and at the mask of a 0 bit the output is right.
    /// At the mask of a 1 bit the gate's (0, 0, 0) reads as the identity
    /// and the output is r·π less 2^(i+1)·π: for an input chosen
    /// independently of the masks an event of probability about 2^-380 a
    /// bit, the same on BN254.
    #[test]
    fn evaluating_at_a_mask() {
        let rng = &mut ChaCha20Rng::seed_from_u64(28);
        let r = Fr::rand(rng);
        let mut replay = rng.clone();
        let (gc, ek) = garble(r, rng);
        let _: Salt = replay.gen();
        let _: Label = replay.gen();
        for _ in 0..circuit().inputs {
            let _: Label = replay.gen();
        }
        let rho = masks(&mut replay);
        let bits = scalar_bits(r);
        let eval = |p: &G1Affine| {
            let x = input(p);
            evaluate(&gc, &x, &ek.encode(&x))
        };
        let one = (0..SCALARS).find(|i| bits[*i]).unwrap();
        let zero = (0..SCALARS).find(|i| !bits[*i]).unwrap();
        assert!(!rho[one].is_in_correct_subgroup_assuming_on_curve());

        let pi = -rho[one];
        assert_eq!(eval(&pi), g1_part(&pi) * r);
        let pi = rho[zero];
        assert_eq!(eval(&pi), g1_part(&pi) * r);

        let pi = rho[one];
        let out = eval(&pi);
        let model = (0..SCALARS).rev().fold(G1Projective::zero(), |acc, j| {
            let q = match (j == one, bits[j]) {
                (true, _) => G1Projective::zero(),
                (false, true) => rho[j] + pi,
                (false, false) => rho[j].into_group(),
            };
            acc.double() + q
        });
        assert_eq!(out, model);
        let right = g1_part(&pi) * r;
        assert_ne!(out, right);
        let missing = (0..=one).fold(pi.into_group(), |acc, _| acc.double());
        assert_eq!(out + missing, right);
    }

    /// The matrix of the Lean proof is the matrix of `coeffs`. The rows of
    /// proofs/BabeCofactor/CoeffsVectors.lean, which Lean proves to be the
    /// entries of its `coeffs 4 x₁ y₁` and `coeffs₀ x₁ y₁` at integer points,
    /// are the entries of `coeffs` at the same points. An entry is a
    /// polynomial of degree at most 2 in each of x₁ and y₁ on both sides (on
    /// this side by reading `coeffs`, which the test does not check), so
    /// agreeing on {0, 1, 2, 3}² is agreeing everywhere. What applies the
    /// matrix, `garble` and `evaluate`, is not covered here.
    #[test]
    fn the_matrix_is_the_one_proved_in_lean() {
        let path = concat!(env!("CARGO_MANIFEST_DIR"), "/../../proofs/BabeCofactor/CoeffsVectors.lean");
        let text = std::fs::read_to_string(path).unwrap();
        let fq = |s: &str| {
            let v: i64 = s.parse().unwrap();
            let a = Fq::from(v.unsigned_abs());
            if v < 0 { -a } else { a }
        };
        let is_row = |l: &&str| l.strip_prefix("  (").is_some_and(|r| r.starts_with(|c: char| c.is_ascii_digit()));
        let mut seen = Vec::new();
        for line in text.lines().filter(is_row) {
            let row = line.trim_start_matches("  (").trim_end_matches(',').trim_end_matches("])");
            let (head, entries) = row.split_once(", [").unwrap();
            let head: Vec<u64> = head.split(", ").map(|s| s.parse().unwrap()).collect();
            let [delta, x, y] = head[..] else { panic!("{line}") };
            let entries: Vec<Fq> = entries.split(", ").map(fq).collect();
            let phi = G1Affine::new_unchecked(Fq::from(x), Fq::from(y));
            assert_eq!(coeffs(delta == 1, &phi).concat(), entries, "{line}");
            seen.push((delta, x, y));
        }
        let grid = |delta: u64, n: u64| (0..n).flat_map(move |x| (0..n).map(move |y| (delta, x, y)));
        assert_eq!(seen, grid(1, 4).chain(grid(0, 2)).collect::<Vec<_>>());
    }
}
