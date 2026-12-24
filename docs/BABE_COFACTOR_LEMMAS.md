# BABE's garbled circuit on BLS12-381 without a subgroup check: two lemmas

This note is written for an external auditor. It states and argues two lemmas about the cofactor handling of the garbled circuit for `π ↦ r·π` in `crates/babe/src/bls12_381`, as it stands at commit `24df0d9`. The circuit takes any point of the curve E(Fp), not only a point of G1, because checking membership in G1 in gates is too expensive. Two changes were made to make that safe: the masks are sampled from the whole curve, and the scalar is garbled as an integer multiple of the effective cofactor. Lemma A is the algebra behind the masks and the integer scalar. Lemma B is the addition formula the gates apply, with its exceptional cases. Section 6 combines them into one statement with an explicit statistical distance. Both lemmas are proved in Lean 4 against Mathlib, in `proofs/`: each part below is followed by its Lean statement, and section 10 says how to read, rebuild and check them. Section 6 is a paper argument from the two lemmas and is not in Lean. Section 8 says what the note does not show, and that list matters as much as the lemmas: this is not a security proof of the construction.

Roles. The garbler is BABE's verifier and the evaluator is BABE's prover, as `crates/babe/src/lib.rs` names them. In this repository's deployment the hub is the evaluator (it signs π1 on chain and is given its labels) and the user garbles. The note says garbler and evaluator throughout.

The paper is BABE, ePrint 2026/065. The section and theorem numbers used here (section 5.6, Construction 2, Theorem 4, Remark 4, Lemma 5) are the ones the code's documentation cites. The paper's PDF could not be retrieved while this note was written, so nothing here is quoted from it and the comparison with the paper's own statements is left to the reader.

## 1. Notation

p is the base field's prime and E the curve y² = x³ + 4 over Fp. A = E(Fp) is its group of points, written additively, with O the point at infinity. G1 = A[q] is the subgroup of prime order q. z = −0xd201000000010000 is the curve's parameter and h = 1 − z = 0xd201000000010001 the effective cofactor (`H_EFF`). n = 319 is the number of scalar bits (`SCALARS`). g is G1's generator. For a tuple Q in Aⁿ, w(Q) = Σ 2^i·Q_i, the sum over i = 0, …, n − 1. For an integer k and a point P, k·P is the multiple of P.

## 2. The model of what the evaluator decodes

All references are to `crates/babe/src/bls12_381/` at `24df0d9`.

**The scalar.** The witness encryption's scalar is r in Fq. The garbler sets s = r/h in Fq, takes s as an integer in [0, q) and garbles the bits r_0, …, r_{n−1} of the integer R = h·s (`scalar_bits`, garble.rs:58). R < 2ⁿ, and R ≡ r modulo q.

**The input point.** The circuit's input is 762 bits. Its Boolean part (`build`, gadget.rs:41) checks that they are two coordinates x, y < p with y² = x³ + 4 and outputs the bits of the features x, y, x², y², xy of that point, or of g when a check fails (gadget.rs:54 to 66). It does not check membership in G1. So the rest of the circuit computes on a point π' that is a finite point of E(Fp), any of them, or g. The input (0, 0), which stands for the point at infinity in the encoding of π1 (`input`, gadget.rs:30), is not on the curve and gives π' = g.

**The masks.** `masks` (garble.rs:158) draws ρ_1, …, ρ_{n−1} independently and uniformly among the finite points of E(Fp) (`sample_point`, garble.rs:69: a uniform x, kept if x³ + 4 is a square, and a uniform choice between the two roots; no point has y = 0 by H1, so each finite point has the same probability), sets ρ_0 = −Σ_{i≥1} 2^i·ρ_i, and starts over if ρ_0 = O. The result is uniform on K* = {ρ in Aⁿ : w(ρ) = O and ρ_i ≠ O for every i}.

**The gate.** For bit i, `coeffs(r_i, ρ_i)` (garble.rs:141) is a 3×6 matrix C(r_i, ρ_i) over Fp that is applied to u(π') = (1, x, y, x², y², xy) and gives a triple (X_i, Y_i, Z_i). With ρ_i = (x1, y1): for r_i = 0 the triple is (x1, y1, 1), and for r_i = 1 it is

    X = 8 + x1²·x − 2·y1·y + x1·x²
    Y = 12·y1 − (y1² + 12)·y + 3·x1·y1·x² + y1·y² − 3·x1²·x·y
    Z = x − x1

where 8 = 2b and 12 = 3b for b = 4. The garbler draws λ_i uniformly among the nonzero elements of Fp (garble.rs:199) and the dense randomized encoding carries T_i = (λ_i²·X_i, λ_i³·Y_i, λ_i·Z_i).

**The decoding.** `evaluate` (garble.rs:231) recovers each coordinate of T_i as the constant term plus, for each feature bit k, the shift of the label it holds and, when the bit is 1, the table entry (garble.rs:256 to 272). An entry is `D + shift(L⁰) − shift(L¹)` and the constant term carries `−Σ shift(L⁰)` (garble.rs:207 to 221), so the shifts cancel in the sum and what remains is exactly T_i, for an honest garbler and the labels of the input's bits. It then reads T_i as a Jacobian point with `new_unchecked` (garble.rs:273), which arkworks takes to be O when the third coordinate is 0 and (X/Z², Y/Z³) otherwise, and returns Σ 2^i·[T_i] (garble.rs:275).

**The view.** In this note the view is the tuple (T_0, …, T_{n−1}) of decoded triples, as a random variable over (ρ, λ), for fixed s and fixed input bits. The other things the evaluator holds (the tables, the constant terms, her labels) are outside the model: see section 8.

## 3. Hypotheses about BLS12-381

The lemmas are stated for an abstract finite commutative group and an abstract field. Three facts about BLS12-381 instantiate them. They are hypotheses in the Lean development and are established outside it. In Lean, H1 is `hodd : Odd (Nat.card A)`, H2 is `H2 : h * h' ≡ 1 [MOD q]` and H3 is `H3 : ∀ a : A, q • h • a = 0`; each appears only in the statements that use it.

- **H1.** #E(Fp) is odd. Equivalently no point has y = 0.
- **H2.** h is invertible modulo q.
- **H3.** h·P is in G1 for every P in E(Fp).

H3 needs the structure of E(Fp) and not only its order. #E(Fp) = 3·m²·q with m = 11·10177·859267·52437899 and h = 3·m, so the part of the group of order prime to q has 3·m² elements while h is only 3·m: H3 holds because that part is not cyclic, E(Fp) ≅ Z/m × Z/(3·m·q).

What establishes them: `proofs/scripts/bls12_381_hypotheses.py` (Python 3, standard library only, about ten seconds). It checks the relations among the constants; proves #E(Fp) = 3·m²·q from the generator having order q, Hasse's bound and q > 4·√p; checks H1 (the order is odd, and −4 is not a cube modulo p) and H2 (a gcd); and proves H3 by a certificate: for each prime ℓ dividing m it exhibits two points of order ℓ, the second outside the subgroup generated by the first (decided exactly, by baby-step giant-step over all ℓ multiples), so the Sylow ℓ-subgroup, of order ℓ², is (Z/ℓ)² and is killed by ℓ. The primality of p and q is checked by Miller-Rabin to 40 bases, which is a probabilistic test of a standard published fact; the small primes are checked by trial division. For H3 the reference is RFC 9380, which defines `clear_cofactor(P) := h_eff * P` as producing a point of the prime-order subgroup (section 7) and gives h_eff = 0xd201000000010001 for BLS12-381 G1 (section 8.8.1), citing Wahby and Boneh, ePrint 2019/403, section 5. The Rust code already relies on H3: `g1_part` (garble.rs:52) calls arkworks' `clear_cofactor`, which multiplies by 1 − z.

## 4. Lemma A: the masks and the integer scalar

**Lemma A.** Let A be a finite commutative group, n ≥ 1, w(Q) = Σ_{i<n} 2^i·Q_i for Q in Aⁿ, and S(P) = {Q in Aⁿ : w(Q) = P} for P in A. Let r_0, …, r_{n−1} be bits, R = Σ 2^i·r_i, π in A, and τ(ρ) = (r_i·π + ρ_i)_i. The Lean statements are those of `proofs/BabeCofactor/Masks.lean`, where `wsum` is w, `scalar r` is R, `shift r π` is τ, and A is any commutative group, finite where a count is taken:

```lean
variable {A : Type*} [AddCommGroup A] {n : ℕ}

def wsum (Q : Fin n → A) : A := ∑ i : Fin n, 2 ^ (i : ℕ) • Q i

def scalar (r : Fin n → Bool) : ℕ := ∑ i : Fin n, 2 ^ (i : ℕ) * (r i).toNat

def shift (r : Fin n → Bool) (π : A) (ρ : Fin n → A) : Fin n → A :=
  fun i => (r i).toNat • π + ρ i
```

**(a)** τ is a bijection of Aⁿ and w(τ(ρ)) = R·π + w(ρ). So τ restricts to a bijection from S(O) onto S(R·π). Every S(P) has |A|^{n−1} elements. Hence if ρ is uniform on S(O), τ(ρ) is uniform on S(R·π), a set that depends on (r, π) only through R·π.

```lean
theorem wsum_shift (r : Fin n → Bool) (π : A) (ρ : Fin n → A) :
    wsum (shift r π ρ) = scalar r • π + wsum ρ

def maskEquiv (r : Fin n → Bool) (π : A) :
    {ρ : Fin n → A // wsum ρ = 0} ≃ {Q : Fin n → A // wsum Q = scalar r • π}

theorem maskEquiv_apply (r : Fin n → Bool) (π : A) (ρ : {ρ : Fin n → A // wsum ρ = 0}) :
    (maskEquiv r π ρ : Fin n → A) = shift r π ρ

theorem card_fiber [Finite A] (P : A) :
    Nat.card {Q : Fin (n + 1) → A // wsum Q = P} = Nat.card A ^ n
```

**(b)** τ maps S*(O) = {ρ in S(O) : ρ_i ≠ O for every i} onto {Q in S(R·π) : Q_i ≠ r_i·π for every i}, a set that does depend on r. If n ≥ 2 and |A| is odd then for every P, every index i and every c in A, exactly |A|^{n−2} elements Q of S(P) have Q_i = c. Hence for every finite set B of pairs (i, c), at most |B|·|A|^{n−2} elements Q of S(P) have Q_i = c for some (i, c) in B: a fraction at most |B|/|A| of S(P). In particular the ρ of S(O) with some ρ_i = O, which the code excludes, are a fraction at most n/|A| of S(O). Lean states the two fractions without a division, as |excluded|·|A| ≤ |B|·|S(P)|, and takes tuples of length n + 2 for n ≥ 2.

```lean
theorem maskEquiv_ne_zero_iff (r : Fin n → Bool) (π : A) (ρ : {ρ : Fin n → A // wsum ρ = 0}) :
    (∀ i, (ρ : Fin n → A) i ≠ 0) ↔ ∀ i, (maskEquiv r π ρ : Fin n → A) i ≠ (r i).toNat • π

theorem card_slice [Finite A] (hodd : Odd (Nat.card A)) (P c : A) (i : Fin (n + 2)) :
    Nat.card {Q : Fin (n + 2) → A // wsum Q = P ∧ Q i = c} = Nat.card A ^ n

theorem card_excluded_le [Finite A] (hodd : Odd (Nat.card A)) (P : A)
    (B : Finset (Fin (n + 2) × A)) :
    Nat.card {Q : Fin (n + 2) → A // wsum Q = P ∧ ∃ p ∈ B, Q p.1 = p.2} * Nat.card A
      ≤ B.card * Nat.card {Q : Fin (n + 2) → A // wsum Q = P}

theorem card_zero_mask_le [Finite A] (hodd : Odd (Nat.card A)) :
    Nat.card {ρ : Fin (n + 2) → A // wsum ρ = 0 ∧ ∃ i, ρ i = 0} * Nat.card A
      ≤ (n + 2) * Nat.card {ρ : Fin (n + 2) → A // wsum ρ = 0}
```

**(c)** Let h and q be integers with q·(h·a) = O for every a in A (H3). Then (h·s)·π = s·(h·π) depends on s only modulo q. If moreover h·h' ≡ 1 modulo q (H2) and g1(π) = h'·(h·π), then g1(π) is in A[q], π − g1(π) is in A[h], g1 is the identity on A[q], and (h·s)·π = r·g1(π) for every integer r ≡ h·s modulo q. In Lean h, h', q, s and r are natural numbers, as they are in the code, and the last statement is the form used in section 6: for the bits of h·s, S(R·π) is S(r·g1(π)).

```lean
def g1Part (h h' : ℕ) (π : A) : A := h' • h • π

theorem lift_smul_congr {h q : ℕ} (H3 : ∀ a : A, q • h • a = 0) (π : A) {s s' : ℕ}
    (hs : s ≡ s' [MOD q]) : (h * s) • π = (h * s') • π

theorem q_smul_g1Part {h h' q : ℕ} (H3 : ∀ a : A, q • h • a = 0) (π : A) :
    q • g1Part h h' π = 0

theorem h_smul_sub_g1Part {h h' q : ℕ} (H2 : h * h' ≡ 1 [MOD q]) (H3 : ∀ a : A, q • h • a = 0)
    (π : A) : h • (π - g1Part h h' π) = 0

theorem g1Part_of_torsion {h h' q : ℕ} (H2 : h * h' ≡ 1 [MOD q]) {a : A} (ha : q • a = 0) :
    g1Part h h' a = a

theorem lift_smul_eq_smul_g1Part {h h' q : ℕ} (H2 : h * h' ≡ 1 [MOD q])
    (H3 : ∀ a : A, q • h • a = 0) (π : A) {r s : ℕ} (hr : r ≡ h * s [MOD q]) :
    (h * s) • π = r • g1Part h h' π

theorem wsum_eq_iff_of_lift {h h' q : ℕ} (H2 : h * h' ≡ 1 [MOD q]) (H3 : ∀ a : A, q • h • a = 0)
    (bits : Fin n → Bool) {r s : ℕ} (hbits : scalar bits = h * s) (hr : r ≡ h * s [MOD q]) (π : A)
    (Q : Fin n → A) : wsum Q = scalar bits • π ↔ wsum Q = r • g1Part h h' π
```

*Proof.* (a) τ is the translation by the tuple (r_i·π)_i, whose inverse is the translation by its negative, and w is additive with w((r_i·π)_i) = (Σ 2^i·r_i)·π = R·π. So w(ρ) = O if and only if w(τ(ρ)) = R·π. The map Q ↦ (Q_1, …, Q_{n−1}) is a bijection from S(P) to A^{n−1}, because the weight of Q_0 is 1 and Q_0 = P − Σ_{i≥1} 2^i·Q_i is determined by the others.

(b) Q_i = r_i·π + ρ_i equals r_i·π exactly when ρ_i = O. For the count, take i ≥ 1 first: fixing Q_i = c leaves the n − 2 coordinates other than 0 and i free, and Q_0 is determined, which needs n ≥ 2 and nothing else. For i = 0, fixing Q_0 = c leaves the equation 2·Q_1 = P − c − Σ_{i≥2} 2^i·Q_i; doubling is a bijection of A because |A| is odd, so Q_1 is determined by the n − 2 free coordinates Q_2, …, Q_{n−1}. The last claim is the union bound.

(c) (h·s)·π = s·(h·π), and h·π has order dividing q, so its multiples depend on s modulo q only. g1(π) is a multiple of h·π, so q·g1(π) = O. h·(π − h'·h·π) = (1 − h·h')·(h·π) = O, because 1 − h·h' is a multiple of q. For a in A[q], h'·h·a = a for the same reason. And r·g1(π) = (r·h')·(h·π) = s·(h·π), since r·h' ≡ h·s·h' ≡ s modulo q. ∎

The Lean proofs follow these lines, except for the two counts: there, the fibers of a surjective homomorphism of finite groups all have the same number of elements (`card_fiber_mul`), applied to w for (a) and to Q ↦ (w(Q), Q_i) for (b), whose surjectivity is where oddness enters.

*Remarks.* These are on paper only. Oddness is used once, for the coordinate ρ_0 that the others determine. Without it the slice Q_0 = c has either no element or |A[2]|·|A|^{n−2}, and the bound becomes (|B| − |B_0| + |A[2]|·|B_0|)/|A| with B_0 the pairs of index 0. n ≥ 2 is needed: for n = 1, S(O) = {O} and S*(O) is empty. For |A| = N odd the number of nonzero masks is exactly |S*(O)| = ((N − 1)ⁿ + (−1)ⁿ·(N − 1))/N: each 2^i is an automorphism of A, so the count is that of n-tuples of nonzero elements with sum O, which satisfies a_1 = 0 and a_n + a_{n−1} = (N − 1)^{n−1} (the first n − 1 entries are any nonzero tuple; either they sum to O, or the last entry is determined and nonzero). This is stated for completeness; only the bound in (b) is used below.

## 5. Lemma B: the addition done in gates

**Lemma B.** Let F be a field, b in F, and E_b the curve y² = x³ + b with the group law on its nonsingular points. Let ϕ = (x1, y1) and π = (x, y) be nonsingular points of E_b, and

    X = 2b + x1²·x − 2·y1·y + x1·x²
    Y = 3b·y1 − (y1² + 3b)·y + 3·x1·y1·x² + y1·y² − 3·x1²·x·y
    Z = x − x1.

The Lean statements are those of `proofs/BabeCofactor/Gate.lean`. The matrix is defined over any commutative ring, `gate b x₁ y₁ x y` is the triple (X, Y, Z), and `gate_eq` says so:

```lean
variable {R : Type*} [CommRing R]

def features (x y : R) : Fin 6 → R := ![1, x, y, x ^ 2, y ^ 2, x * y]

def coeffs (b x₁ y₁ : R) : Fin 3 → Fin 6 → R :=
  ![![2 * b, x₁ ^ 2, -(2 * y₁), x₁, 0, 0],
    ![3 * b * y₁, 0, -(y₁ ^ 2 + 3 * b), 3 * x₁ * y₁, y₁, -(3 * x₁ ^ 2)],
    ![-x₁, 1, 0, 0, 0, 0]]

def coeffs₀ (x₁ y₁ : R) : Fin 3 → Fin 6 → R :=
  ![![x₁, 0, 0, 0, 0, 0], ![y₁, 0, 0, 0, 0, 0], ![1, 0, 0, 0, 0, 0]]

def apply (C : Fin 3 → Fin 6 → R) (u : Fin 6 → R) : Fin 3 → R := fun j => ∑ k, C j k * u k

def gate (b x₁ y₁ x y : R) : Fin 3 → R := apply (coeffs b x₁ y₁) (features x y)

def gate₀ (x₁ y₁ x y : R) : Fin 3 → R := apply (coeffs₀ x₁ y₁) (features x y)

theorem gate_eq (b x₁ y₁ x y : R) : gate b x₁ y₁ x y =
    ![2 * b + x₁ ^ 2 * x - 2 * y₁ * y + x₁ * x ^ 2,
      3 * b * y₁ - (y₁ ^ 2 + 3 * b) * y + 3 * x₁ * y₁ * x ^ 2 + y₁ * y ^ 2 - 3 * x₁ ^ 2 * (x * y),
      x - x₁]

theorem gate₀_eq (x₁ y₁ x y : R) : gate₀ x₁ y₁ x y = ![x₁, y₁, 1]

def scale (l : R) (T : Fin 3 → R) : Fin 3 → R := ![l ^ 2 * T 0, l ^ 3 * T 1, l * T 2]
```

The curve and its group are Mathlib's: `curve b` is the Weierstrass curve with coefficients (0, 0, 0, 0, b), `(curve b).Point` is Mathlib's type of its nonsingular points with a point at infinity, and `+` on it is Mathlib's group law. `jac` is J.

```lean
variable {F : Type*} [Field F] [DecidableEq F]

abbrev curve (b : F) : WeierstrassCurve.Affine F := ⟨0, 0, 0, 0, b⟩

def jac {b : F} : (curve b).Point → F → Fin 3 → F
  | .zero, μ => ![μ ^ 2, μ ^ 3, 0]
  | .some x y _, μ => ![μ ^ 2 * x, μ ^ 3 * y, μ]
```

**(a)** If x ≠ x1 then (X/Z², Y/Z³) is the point ϕ + π.

```lean
theorem gate_add {b x₁ y₁ x y : F} (h₁ : (curve b).Nonsingular x₁ y₁)
    (h₂ : (curve b).Nonsingular x y) (hx : x ≠ x₁) :
    ∃ h₃ : (curve b).Nonsingular (gate b x₁ y₁ x y 0 / gate b x₁ y₁ x y 2 ^ 2)
        (gate b x₁ y₁ x y 1 / gate b x₁ y₁ x y 2 ^ 3),
      Point.some _ _ h₁ + Point.some _ _ h₂ = Point.some _ _ h₃
```

**(b)** If π = −ϕ, that is x = x1 and y = −y1, then (X, Y, Z) = ((2·y1)², (2·y1)³, 0), and ϕ + π = O. The first statement needs only that ϕ is on the curve.

```lean
theorem gate_neg {b x₁ y₁ : F} (h₁ : (curve b).Equation x₁ y₁) :
    gate b x₁ y₁ x₁ (-y₁) = ![(2 * y₁) ^ 2, (2 * y₁) ^ 3, 0]

theorem add_eq_zero_of_neg {b x₁ y₁ x y : F} (h₁ : (curve b).Nonsingular x₁ y₁)
    (h₂ : (curve b).Nonsingular x y) (hx : x = x₁) (hy : y = -y₁) :
    Point.some _ _ h₁ + Point.some _ _ h₂ = 0
```

**(c)** If π = ϕ then (X, Y, Z) = (0, 0, 0). Conversely (X, Y, Z) = (0, 0, 0) only if π = ϕ. Both need only that the two points are on the curve.

```lean
theorem gate_self {b x₁ y₁ : F} (h₁ : (curve b).Equation x₁ y₁) :
    gate b x₁ y₁ x₁ y₁ = ![0, 0, 0]

theorem gate_eq_zero_iff {b x₁ y₁ x y : F} (h₁ : (curve b).Equation x₁ y₁)
    (h₂ : (curve b).Equation x y) : gate b x₁ y₁ x y = ![0, 0, 0] ↔ x = x₁ ∧ y = y₁
```

**(d)** For a point P and μ ≠ 0 in F let J(P, μ) = (μ²·x_P, μ³·y_P, μ) if P is finite and J(O, μ) = (μ², μ³, 0). J is injective. For every λ in F the scaled triple (λ²·X, λ³·Y, λ·Z) equals J(ϕ + π, λ·(x − x1)) in case (a) and J(O, λ·2·y1) in case (b), and (λ²·x1, λ³·y1, λ) = J(ϕ, λ). So whenever π ≠ ϕ there is c ≠ 0 with (λ²·X, λ³·Y, λ·Z) = J(ϕ + π, λ·c) for every λ, and since λ ↦ λ·c is a bijection of the nonzero elements of F, for λ uniform and nonzero the scaled triple is distributed as J(ϕ + π, μ) with μ uniform and nonzero: a distribution that depends on the point ϕ + π only. Lean states the three algebraic facts this sentence rests on (the triple is J of the sum at λ·c, J is injective, λ ↦ λ·c is a bijection) and not the sentence about distributions.

```lean
theorem scale_gate {b x₁ y₁ x y : F} (h₁ : (curve b).Nonsingular x₁ y₁)
    (h₂ : (curve b).Nonsingular x y) (hne : ¬(x = x₁ ∧ y = y₁)) :
    ∃ c : F, c ≠ 0 ∧ ∀ l : F,
      scale l (gate b x₁ y₁ x y) = jac (Point.some _ _ h₁ + Point.some _ _ h₂) (l * c)

theorem scale_gate₀ {b x₁ y₁ : F} (h₁ : (curve b).Nonsingular x₁ y₁) (x y l : F) :
    scale l (gate₀ x₁ y₁ x y) = jac (Point.some _ _ h₁) l

theorem jac_injective {b : F} {P P' : (curve b).Point} {μ μ' : F} (hμ : μ ≠ 0) (hμ' : μ' ≠ 0)
    (h : jac P μ = jac P' μ') : P = P' ∧ μ = μ'

theorem mul_right_bijective_ne_zero {c : F} (hc : c ≠ 0) :
    Function.Bijective fun l : {l : F // l ≠ 0} =>
      (⟨l * c, mul_ne_zero l.2 hc⟩ : {l : F // l ≠ 0})
```

Every pair of points falls under (a), (b) or (c), since x = x1 forces y² = y1². There is no hypothesis on the order of π or ϕ and none on any subgroup. No characteristic is excluded: the statement is about the nonsingular points of E_b, on which the chord and tangent law is a group law for every Weierstrass curve over every field. Characteristics 2 and 3, and b = 0, matter in one place only, the passage from "on the curve", which is what the gates check, to "nonsingular": if 2 ≠ 0, 3 ≠ 0 and b ≠ 0 in F, every point of E_b is nonsingular. In (b), 2·y1 ≠ 0 exactly when π ≠ ϕ, so (b) and (c) overlap exactly on points of order 2, where both give (0, 0, 0). The Lean statements above carry no hypothesis on the characteristic, on b or on any order, and the one place where 2, 3 and b enter is:

```lean
theorem nonsingular_of_equation {b x y : F} (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0) (hb : b ≠ 0)
    (h : (curve b).Equation x y) : (curve b).Nonsingular x y
```

*Proof.* Write λ0 = (y − y1)/(x − x1) for the chord's slope. The sum ϕ + π for x ≠ x1 is (x3, y3) with x3 = λ0² − x1 − x and y3 = λ0·(x1 − x3) − y1. Multiply by Z² and Z³: Z²·x3 = (y − y1)² − (x + x1)·(x − x1)² and Z³·y3 = (y − y1)·(x1·Z² − Z²·x3) − y1·Z³. Expanding, (y − y1)² = y² + y1² − 2·y1·y = x³ + x1³ + 2b − 2·y1·y by the two curve equations, and (x + x1)·(x − x1)² = x³ − x1·x² − x1²·x + x1³, so Z²·x3 = 2b − 2·y1·y + x1·x² + x1²·x = X. Then x1·Z² − X = x1³ − 3·x1²·x − 2b + 2·y1·y, and expanding (y − y1)·(x1·Z² − X) − y1·(x − x1)³ and replacing x³ by y² − b and x1³ by y1² − b gives Y. The curve equations are the only facts used, so the two identities hold over every field. (b) Put x = x1 and y = −y1: X = 2b + 2·x1³ + 2·y1² = 4·y1² and Y = 6b·y1 + 6·x1³·y1 + 2·y1³ = 8·y1³, by y1² = x1³ + b. (c) Put x = x1 and y = y1: X = 2·(b + x1³ − y1²) = 0 and Y = 3b·y1 − y1³ − 3b·y1 + 3·x1³·y1 + y1³ − 3·x1³·y1 = 0. Conversely Z = 0 gives x = x1, hence y = ±y1; if y = −y1 then X = (2·y1)² = 0 gives y1 = −y1 = y. (d) J(P, μ) has third coordinate 0 exactly for P = O, and otherwise determines μ and then x_P and y_P; for P = O it determines μ = μ³/μ². The three equalities are (a) and (b) multiplied through. ∎

**What the code does in case (c).** T_i = (0, 0, 0) for every λ_i. `evaluate` reads it as O, where the sum is 2·ρ_i, and returns R·π' − 2^{i+1}·π'. This is the one exceptional input of the gate, "the input equals the mask of a 1 bit". It is the same on BN254 (`crates/babe/src/bn254/garble.rs` has the same matrix with 6 and 9 for b = 3), and its probability for an input fixed independently of the masks is counted in section 6.

## 6. The two lemmas together

**Claim.** Assume H1, H2, H3. Fix s, hence R and r, and fix the input bits, hence π', independently of the garbler's (ρ, λ). Let P = R·π', which is r·g1(π') by Lemma A (c), with g1 the code's `g1_part`. Let D_P be the distribution of (J(Q_i, μ_i))_i for Q uniform on S(P) and μ_0, …, μ_{n−1} independent, uniform and nonzero in Fp. D_P is determined by P alone. Then the statistical distance between the view (T_i)_i and D_P is at most

    ε = (n + wt(R)) / #E(Fp) ≤ 2n / #E(Fp) = 638 / #E(Fp) < 2^−371,

where wt(R) is the number of 1 bits of R. In words: for an input that does not depend on the masks, what the evaluator decodes can be simulated from the circuit's intended output r·g1(π'), up to ε.

*Proof.* The sample space of the view is Ω = K* × (Fp*)ⁿ and that of D_P is Ω' = S(P) × (Fp*)ⁿ, both uniform. Let Bad be the set of ρ in K* with ρ_i = π' for some i with r_i = 1. By Lemma B, for ρ outside Bad and every i there is c_i ≠ 0, a function of (r_i, ρ_i, π'), with T_i = J(r_i·π' + ρ_i, λ_i·c_i): c_i = 1 if r_i = 0, c_i = x − x(ρ_i) in case (a), c_i = 2·y(ρ_i) in case (b). Put c_i = 1 on Bad. Then Φ(ρ, λ) = (τ(ρ), (λ_i·c_i)_i) is an injection from Ω into Ω' (Lemma A (a), and λ ↦ (λ_i·c_i)_i is a bijection for each ρ), and the view at (ρ, λ) is the D_P sample at Φ(ρ, λ) whenever ρ is outside Bad. Its image on the complement of Bad is G × (Fp*)ⁿ with G = {Q in S(P) : Q_i ≠ r_i·π' for every i, and Q_i ≠ 2·π' for every i with r_i = 1}, by Lemma A (b). Two uniform distributions on finite sets Ω and Ω', with |Ω| ≤ |Ω'|, pushed through maps that agree along an injection defined on a subset whose image is G', are at statistical distance at most 1 − |G'|/|Ω'|: for any event, the two probabilities are a/|Ω| + β and a/|Ω'| + β' with the same count a ≤ |G'|, 0 ≤ β ≤ 1 − |G'|/|Ω| and 0 ≤ β' ≤ 1 − |G'|/|Ω'|, and both differences are at most 1 − |G'|/|Ω'|. Here that is |S(P) ∖ G|/|S(P)|, and S(P) ∖ G is the set of Q with Q_i = c for some (i, c) in B = {(i, r_i·π') : i < n} ∪ {(i, 2·π') : r_i = 1}, which has n + wt(R) elements. Lemma A (b) applies because n = 319 ≥ 2 and #E(Fp) is odd (H1), and gives |S(P) ∖ G|/|S(P)| ≤ (n + wt(R))/|A|. ∎

This claim is not in Lean. Each step that is not the final inequality between two uniform distributions is one of the Lean statements: P = r·g1(π') and S(R·π') = S(P) are `lift_smul_eq_smul_g1Part` and `wsum_eq_iff_of_lift`; the c_i and the form of T_i are `scale_gate` and `scale_gate₀`; the injectivity of Φ and of the map from Ω' to tuples of triples is `maskEquiv`, `mul_right_bijective_ne_zero` and `jac_injective`; the description of G is `maskEquiv_ne_zero_iff` and the definition of Bad, which `gate_eq_zero_iff` shows to be exactly the masks for which some triple is (0, 0, 0); the count is `card_excluded_le`.

The two kinds of excluded tuples are the two ways the view departs from the ideal one. Q_i = r_i·π' is the mask ρ_i = O, which the code never draws: so a decoded O at position i (which happens when ρ_i = −π', Lemma B (b)) shows r_i = 1, and a decoded π' at position i shows r_i = 0. Q_i = 2·π' with r_i = 1 is the mask ρ_i = π', Lemma B (c): the triple (0, 0, 0) shows r_i = 1 and the output is wrong. Each has probability about 1/#E(Fp) per bit for an input independent of the masks, whatever the order of π': an input of order 3 or 11 meets the same two exceptional masks ±π' as any other point.

## 7. Why each of the two changes is needed

**Masks in G1 only.** Suppose the masks are drawn in a subgroup G of A and π is outside G. Then Q_i = r_i·π + ρ_i is in G exactly when r_i = 0. On BLS12-381 with G = G1, the evaluator submits a π with a component of small order and tests q·Q_i = O for each i: she reads every bit of the scalar. Lemma A (a) with A the whole curve removes this: the masks must be uniform on the group the input ranges over.

```lean
theorem masked_mem_subgroup_iff (G : AddSubgroup A) {π ρ : A} (hρ : ρ ∈ G) (hπ : π ∉ G)
    (δ : Bool) : δ.toNat • π + ρ ∈ G ↔ δ = false
```

**No integer lift.** Suppose the bits garbled are those of r in [0, q) itself, with masks of the whole curve. By Lemma A (a) the decoded tuple then depends on r·π only, but r·π is the output, and for π of order ℓ it equals (r mod ℓ)·π, which gives r mod ℓ by a discrete logarithm in a group of ℓ elements. Over the cofactor part, of exponent 3·m ≈ 2^63.7, that is about 64 bits of r. With R = h·s the output is s·(h·π) = r·g1(π) (Lemma A (c)): a function of the G1 part of the input.

```lean
theorem smul_eq_mod_smul {l : ℕ} {π : A} (hl : l • π = 0) (r : ℕ) : r • π = (r % l) • π
```

## 8. What this does not show

- **Inputs that depend on the masks.** Lemmas A and B and the claim of section 6 are statements for an input fixed independently of (ρ, λ). The evaluator in fact chooses her input after she holds the garbled tables, which are functions of (ρ, λ). That she learns nothing useful about the masks from the tables, the constant terms and one label per wire is the computational part of the argument (the hash-derived shifts of the randomized encoding, BABE's Theorem 4 as the code cites it, and the garbling of the Boolean part). It is not modeled here. In particular nothing here covers an evaluator who knows a mask: she could then hit case (b) or (c) of Lemma B on purpose and read that bit.
- **More than one evaluation.** The model has one input and one label per wire.
- **A dishonest garbler.** The tables are assumed to be the ones `garble` produces. Cut-and-choose, the commitments and the shared input secrets are out of scope.
- **The witness encryption and the protocol.** That r·g1(π') is useless to an evaluator without a valid proof, what a π1 outside G1 means for Groth16 and for the native code paths that read π1, and everything on chain, are out of scope. The existing test `a_recorded_disagreement_kept_from_bn254_for_the_audit_no_point_reads_as_none_or_identity_and_garbles_as_g` records where the gates and the native reader of π1 differ on inputs that are no point of the curve.
- **The combination.** Section 6 is a paper argument. Lean proves Lemmas A and B, not the statistical distance.
- **The code.** Lean proves statements about the model of section 2. That the Rust code implements the model is argued by reading (the line references above) and by tests (section 9), not proved. The one mechanical tie between the Lean sources and the Rust code is the comparison of the two matrices described in section 10, with the limits stated there. The Boolean gates are not verified at bit level.
- **BLS12-381's group facts in Lean.** H1, H2, H3 are hypotheses there; section 3 says what establishes them.

## 9. The model against the code

| Model | Code at `24df0d9` | Evidence |
| --- | --- | --- |
| R = h·s, n = 319 bits, R ≡ r mod q | `scalar_bits`, garble.rs:58; `H_EFF`, garble.rs:42; `SCALARS`, garble.rs:48 | reading; test `integer_lift_is_exact_and_preserves_the_we_scalar` |
| π' is the input point or g, any point of the curve | `build`, gadget.rs:41 | reading; test `features_of_points_and_the_fallback` (gadget.rs) |
| ρ uniform on K*, masks of the whole curve | `masks`, garble.rs:158; `sample_point`, garble.rs:69 | reading, with H1; test `masks_cover_the_curve_and_cancel` |
| the matrix C(r_i, ρ_i) is the one of Lemma B | `coeffs`, garble.rs:141 | reading; test `the_matrix_is_the_one_proved_in_lean` (section 10) |
| Lemma B (a) for points of any order | `coeffs`, garble.rs:141 | tests `coeffs_add_points` (points of G1) and `coeffs_add_points_of_the_whole_curve` (masks and inputs outside G1, of order 3, of order 11, in G1, and a sum of the two kinds) |
| Lemma B (b) and (c) | `coeffs`, garble.rs:141 | tests `the_gate_at_minus_the_mask_is_the_identity` and `the_gate_at_the_mask_is_all_zero_where_the_sum_is_its_double` |
| T_i is the λ_i-scaled C(r_i, ρ_i)·u(π') | `garble`, garble.rs:197 to 223; `evaluate`, garble.rs:256 to 273 | reading (the shifts cancel); the end-to-end tests |
| Z = 0 is read as O; the output is Σ 2^i·[T_i] | `evaluate`, garble.rs:273 and 275; arkworks' `is_zero` tests Z only | reading; test `evaluating_at_a_mask`, which replays the garbler's randomness to learn the masks and runs `garble` and `evaluate` at π' = −ρ_i for a 1 bit and π' = ρ_i for a 0 bit (the output is r·g1(π')) and at π' = ρ_i for a 1 bit (the output is r·g1(π') − 2^{i+1}·π', as section 5 says) |
| g1 is `g1_part`; the output is r·g1(π') | `g1_part`, garble.rs:52; `pi1_from_bits`, proof.rs:110 | tests `the_gates_drop_every_cofactor_component`, `the_native_pi1_is_what_the_gates_compute`, `garbling_preserves_the_proof_point_and_removes_torsion` |

The tests are in the tests module of `crates/babe/src/bls12_381/garble.rs` and run by name, for example `cargo test -p lichen-babe evaluating_at_a_mask`.

## 10. The Lean development

`proofs/` is a Lean 4 project (package and library `BabeCofactor`) pinned to Lean `v4.37.1` by `proofs/lean-toolchain` and to Mathlib `v4.37.1`, revision `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`, by `proofs/lake-manifest.json`, which also pins Mathlib's own dependencies. `BabeCofactor/Masks.lean` is Lemma A, `BabeCofactor/Gate.lean` is Lemma B, `BabeCofactor/CoeffsVectors.lean` is the tie to the Rust matrix described below, and `BabeCofactor/Axioms.lean` runs `#print axioms` on every statement quoted in this note under `#guard_msgs`, so the build fails if one of them comes to depend on anything other than `propext`, `Classical.choice` and `Quot.sound`, Lean's three standard axioms (an unfinished proof would show as `sorryAx`). The sources contain no `sorry`, no `admit`, no `axiom` and no `native_decide`.

**Reading the statements.** `Fin n → A` is Aⁿ and `k • a` is the multiple k·a. `{Q // p Q}` is the set of the Q that satisfy p, as a type, `Nat.card` is its number of elements, and `≃` is a bijection given with its inverse. `(r i).toNat` is the bit r_i as 0 or 1. `a ≡ b [MOD q]` is congruence of natural numbers. `![a, b, c]` is a triple T, with coordinates `T 0`, `T 1`, `T 2`. In `Gate.lean`, `(curve b).Equation x y` says that (x, y) is on y² = x³ + b, `(curve b).Nonsingular x y` that it is a nonsingular point of it, and a point of `(curve b).Point` is either `zero` or `some x y h` with `h` a proof of nonsingularity. `[DecidableEq F]` is a requirement of Mathlib's definition of the addition (it compares coordinates) and restricts nothing.

**What is and is not proved there.** Proved: Lemma A (a), (b), (c), Lemma B (a) to (d), and the two statements of section 7, as quoted. Not in Lean: the remarks after Lemma A (the exact count and the case of even order), the sentence about distributions in Lemma B (d), section 6, and H1, H2, H3, which are hypotheses.

**Rebuilding.** From the repository root, with `elan` (Lean's toolchain manager) installed:

    cd proofs
    lake exe cache get BabeCofactor.lean
    lake build

The first command fetches Mathlib at the pinned revision and then its prebuilt object files for the modules these proofs import, and the second compiles the five files of this project: `Build completed successfully` is the result to look for, and an error in `Axioms.lean` is a failed axiom check. Give `cache get` the file name: without it, it downloads the prebuilt files of all of Mathlib, several times more. To install nothing outside the checkout, set these first, from the repository root (`tmp/` is not tracked):

    export ELAN_HOME=$PWD/tmp/elan PATH=$PWD/tmp/elan/bin:$PATH
    export MATHLIB_CACHE_DIR=$PWD/tmp/mathlib-cache XDG_CACHE_HOME=$PWD/tmp/xdg-cache
    export MATHLIB_NO_CACHE_ON_UPDATE=1
    mkdir -p tmp
    curl -sSfL https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh -o tmp/elan-init.sh
    sh tmp/elan-init.sh -y --no-modify-path --default-toolchain none

The whole takes about 7 GB of disk (3.4 for the toolchain, 3.6 for Mathlib's sources and object files, 0.2 for the downloaded archives) and no compilation of Mathlib: the build itself is a matter of seconds, the rest is fetching and unpacking. The hypotheses of section 3 are checked separately by `python3 proofs/scripts/bls12_381_hypotheses.py`.

**The matrix in Lean and the matrix in Rust.** Lean's `coeffs` and the Rust `coeffs` are two transcriptions of one 3×6 matrix, and Lemma B is about the first. `CoeffsVectors.lean` lists as integer literals the 18 entries of `coeffs 4 x₁ y₁` for (x₁, y₁) in {0, 1, 2, 3}² and of `coeffs₀ x₁ y₁` for (x₁, y₁) in {0, 1}². Lean proves that the literals are the entries of its definitions over ℤ (`coeffsVectors_spec`, by evaluation in the kernel), that the points listed are those grids (`coeffsVectors_points`), and that the entries commute with every ring homomorphism (`coeffs_map`, `coeffs₀_map`), so that the entries over Fp at the images of those points are the images of the literals. The Rust test `the_matrix_is_the_one_proved_in_lean` reads the rows from the text of that Lean file at run time, checks that it found exactly those 20 points in that order, and compares each row with `coeffs(δ, (x₁, y₁))` computed in Fp.

What this establishes: the two matrices are equal at 16 masks for a 1 bit and 4 for a 0 bit, with b = 4. From there to every mask is an argument and not a check: each entry is, on both sides, a polynomial of degree at most 2 in each of x₁ and y₁ (in Lean by the definition; in Rust by reading `coeffs`, which only adds and multiplies the two coordinates and constants), and two such polynomials over Fp that agree on a 4×4 grid of distinct values are equal. What it does not establish: that `garble` and `evaluate` apply the matrix to the features as section 2 says, which rests on reading and on the tests of section 9 (their helper `gate` multiplies `coeffs` by u(π') itself); anything about the Boolean part; and it compares the Rust code with the text of the Lean file, so it means something only for a checkout on which the Lean build passes.

## 11. Revisions

- First version: the model, the hypotheses, the two lemmas with their proofs on paper, the combined claim and the limits. The Lean development and the additional Rust tests are not yet written; this note is committed before them, and a later revision quotes each Lean theorem beside its statement here and records any statement that the formalization forced to change.
- Second version, with the Lean development. No statement had to be weakened and no hypothesis added: Lemma B needed nothing on the characteristic, on b or on orders, as claimed. What changed in the statements, all of it in the direction of saying more or saying it more exactly: Lemma A (a)'s bijection is proved for any commutative group and any n, finiteness entering only in the counts; Lemma A (b) states its fractions without a division and gains the bound n/|A| on the excluded masks themselves (`card_zero_mask_le`), which the first version left implicit in the union bound; Lemma A (c) is stated for natural numbers; Lemma B (b) and (c) are proved for points on the curve, nonsingular or not, and (d) for every λ, zero included; Lemma B (d)'s sentence about distributions and all of section 6 stay on paper, and the note now says so where they stand. Added: the Lean quotations, section 10, the five Rust tests of section 9 and the comparison of the two matrices.
