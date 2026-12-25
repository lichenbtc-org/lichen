import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic

/-!
# Lemma B: the addition done in gates

For the curve `y² = x³ + b` over a field, the matrix `C(1, ϕ)` that the garbled circuit applies to
the features `u(π) = (1, x, y, x², y², xy)` of its input gives a Jacobian triple of `ϕ + π` in
Mathlib's group law whenever `π ≠ ϕ`, and `(0, 0, 0)` when `π = ϕ`. No hypothesis is made on the
characteristic, on `b`, or on the orders of the points.
-/

namespace BabeCofactor

open WeierstrassCurve.Affine

section Ring

variable {R : Type*} [CommRing R]

/-- `u(π) = (1, x, y, x², y², xy)`. -/
def features (x y : R) : Fin 6 → R := ![1, x, y, x ^ 2, y ^ 2, x * y]

/-- `C(1, ϕ)` for `y² = x³ + b` and `ϕ = (x₁, y₁)`: its rows give `X`, `Y`, `Z`. -/
def coeffs (b x₁ y₁ : R) : Fin 3 → Fin 6 → R :=
  ![![2 * b, x₁ ^ 2, -(2 * y₁), x₁, 0, 0],
    ![3 * b * y₁, 0, -(y₁ ^ 2 + 3 * b), 3 * x₁ * y₁, y₁, -(3 * x₁ ^ 2)],
    ![-x₁, 1, 0, 0, 0, 0]]

/-- `C(0, ϕ)`. -/
def coeffs₀ (x₁ y₁ : R) : Fin 3 → Fin 6 → R :=
  ![![x₁, 0, 0, 0, 0, 0], ![y₁, 0, 0, 0, 0, 0], ![1, 0, 0, 0, 0, 0]]

/-- `C · u`. -/
def apply (C : Fin 3 → Fin 6 → R) (u : Fin 6 → R) : Fin 3 → R := fun j => ∑ k, C j k * u k

/-- The gate of a 1 bit: `C(1, ϕ) · u(π)`. -/
def gate (b x₁ y₁ x y : R) : Fin 3 → R := apply (coeffs b x₁ y₁) (features x y)

/-- The gate of a 0 bit: `C(0, ϕ) · u(π)`. -/
def gate₀ (x₁ y₁ x y : R) : Fin 3 → R := apply (coeffs₀ x₁ y₁) (features x y)

omit [CommRing R] in
theorem vec3_ext {a a' b b' c c' : R} (ha : a = a') (hb : b = b') (hc : c = c') :
    (![a, b, c] : Fin 3 → R) = ![a', b', c'] := by
  subst ha hb hc
  rfl

theorem gate_eq (b x₁ y₁ x y : R) : gate b x₁ y₁ x y =
    ![2 * b + x₁ ^ 2 * x - 2 * y₁ * y + x₁ * x ^ 2,
      3 * b * y₁ - (y₁ ^ 2 + 3 * b) * y + 3 * x₁ * y₁ * x ^ 2 + y₁ * y ^ 2 - 3 * x₁ ^ 2 * (x * y),
      x - x₁] := by
  funext j
  fin_cases j <;> simp [gate, apply, coeffs, features, Fin.sum_univ_succ] <;> ring

theorem gate₀_eq (x₁ y₁ x y : R) : gate₀ x₁ y₁ x y = ![x₁, y₁, 1] := by
  funext j
  fin_cases j <;> simp [gate₀, apply, coeffs₀, features, Fin.sum_univ_succ]

/-- The garbler's scaling `(λ²X, λ³Y, λZ)`. -/
def scale (l : R) (T : Fin 3 → R) : Fin 3 → R := ![l ^ 2 * T 0, l ^ 3 * T 1, l * T 2]

end Ring

section Field

variable {F : Type*} [Field F] [DecidableEq F]

/-- `y² = x³ + b`. -/
abbrev curve (b : F) : WeierstrassCurve.Affine F := ⟨0, 0, 0, 0, b⟩

/-- The Jacobian triple of a point with parameter `μ`: `(μ²x, μ³y, μ)`, and `(μ², μ³, 0)` for the
point at infinity. -/
def jac {b : F} : (curve b).Point → F → Fin 3 → F
  | .zero, μ => ![μ ^ 2, μ ^ 3, 0]
  | .some x y _, μ => ![μ ^ 2 * x, μ ^ 3 * y, μ]

omit [DecidableEq F] in
theorem jac_zero {b : F} (μ : F) : jac (0 : (curve b).Point) μ = ![μ ^ 2, μ ^ 3, 0] := rfl

omit [DecidableEq F] in
theorem jac_some {b x y : F} (h : (curve b).Nonsingular x y) (μ : F) :
    jac (Point.some x y h) μ = ![μ ^ 2 * x, μ ^ 3 * y, μ] := rfl

omit [DecidableEq F] in
theorem curve_equation_iff {b x y : F} : (curve b).Equation x y ↔ y ^ 2 = x ^ 3 + b := by
  rw [equation_iff]
  simp

/-- Lemma B (a): for `x ≠ x₁`, `(X/Z², Y/Z³)` is the sum in Mathlib's group law. -/
theorem gate_add {b x₁ y₁ x y : F} (h₁ : (curve b).Nonsingular x₁ y₁)
    (h₂ : (curve b).Nonsingular x y) (hx : x ≠ x₁) :
    ∃ h₃ : (curve b).Nonsingular (gate b x₁ y₁ x y 0 / gate b x₁ y₁ x y 2 ^ 2)
        (gate b x₁ y₁ x y 1 / gate b x₁ y₁ x y 2 ^ 3),
      Point.some _ _ h₁ + Point.some _ _ h₂ = Point.some _ _ h₃ := by
  have e₁ := curve_equation_iff.mp h₁.left
  have e₂ := curve_equation_iff.mp h₂.left
  have hx' : x₁ ≠ x := fun h => hx h.symm
  have hz : x - x₁ ≠ 0 := sub_ne_zero.mpr hx
  have hz' : x₁ - x ≠ 0 := sub_ne_zero.mpr hx'
  have key : ∀ X Y : F, (curve b).addX x₁ x ((curve b).slope x₁ x y₁ y) = X →
      (curve b).addY x₁ x y₁ ((curve b).slope x₁ x y₁ y) = Y →
      ∃ h₃ : (curve b).Nonsingular X Y,
        Point.some _ _ h₁ + Point.some _ _ h₂ = Point.some _ _ h₃ := by
    rintro X Y rfl rfl
    exact ⟨_, Point.add_of_X_ne hx'⟩
  apply key
  · rw [gate_eq, slope_of_X_ne hx']
    simp only [addX, Matrix.cons_val_zero, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
    field_simp
    linear_combination (x - x₁) ^ 2 * e₁ + (x - x₁) ^ 2 * e₂
  · rw [gate_eq, slope_of_X_ne hx']
    simp only [addY, negAddY, negY, addX, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
    field_simp
    linear_combination (x₁ - x) ^ 3 * ((y₁ - 2 * y) * e₁ + (2 * y₁ - y) * e₂)

omit [DecidableEq F] in
/-- Lemma B (b): at `π = -ϕ` the gate gives `((2y₁)², (2y₁)³, 0)`. -/
theorem gate_neg {b x₁ y₁ : F} (h₁ : (curve b).Equation x₁ y₁) :
    gate b x₁ y₁ x₁ (-y₁) = ![(2 * y₁) ^ 2, (2 * y₁) ^ 3, 0] := by
  have e := curve_equation_iff.mp h₁
  rw [gate_eq]
  apply vec3_ext
  · linear_combination (-2) * e
  · linear_combination (-6 * y₁) * e
  · ring

/-- Lemma B (b): at `π = -ϕ` the sum is zero. -/
theorem add_eq_zero_of_neg {b x₁ y₁ x y : F} (h₁ : (curve b).Nonsingular x₁ y₁)
    (h₂ : (curve b).Nonsingular x y) (hx : x = x₁) (hy : y = -y₁) :
    Point.some _ _ h₁ + Point.some _ _ h₂ = 0 := by
  apply Point.add_of_Y_eq hx.symm
  simp [negY, hy]

omit [DecidableEq F] in
/-- Lemma B (c): at `π = ϕ` the gate gives `(0, 0, 0)`. -/
theorem gate_self {b x₁ y₁ : F} (h₁ : (curve b).Equation x₁ y₁) :
    gate b x₁ y₁ x₁ y₁ = ![0, 0, 0] := by
  have e := curve_equation_iff.mp h₁
  rw [gate_eq]
  apply vec3_ext
  · linear_combination (-2) * e
  · ring
  · ring

omit [DecidableEq F] in
/-- Lemma B (c): the gate gives `(0, 0, 0)` only at `π = ϕ`. -/
theorem gate_eq_zero_iff {b x₁ y₁ x y : F} (h₁ : (curve b).Equation x₁ y₁)
    (h₂ : (curve b).Equation x y) : gate b x₁ y₁ x y = ![0, 0, 0] ↔ x = x₁ ∧ y = y₁ := by
  constructor
  · intro h
    have e₁ := curve_equation_iff.mp h₁
    have e₂ := curve_equation_iff.mp h₂
    rw [gate_eq] at h
    have hZ : x - x₁ = 0 := by simpa using congrFun h 2
    have hX : 2 * b + x₁ ^ 2 * x - 2 * y₁ * y + x₁ * x ^ 2 = 0 := by simpa using congrFun h 0
    obtain rfl : x = x₁ := sub_eq_zero.mp hZ
    refine ⟨rfl, ?_⟩
    have hsq : (y - y₁) * (y + y₁) = 0 := by linear_combination e₂ - e₁
    rcases mul_eq_zero.mp hsq with hy | hy
    · exact sub_eq_zero.mp hy
    · have hy' : y = -y₁ := eq_neg_of_add_eq_zero_left hy
      subst hy'
      have h4 : (2 * y₁) ^ 2 = 0 := by linear_combination hX + 2 * e₁
      have h2 : 2 * y₁ = 0 := by simpa using h4
      linear_combination -h2
  · rintro ⟨rfl, rfl⟩
    exact gate_self h₁

/-- Lemma B (d): away from `π = ϕ`, the scaled gate is the Jacobian triple of the sum with
parameter `l * c`, for a `c ≠ 0` that does not depend on `l`. -/
theorem scale_gate {b x₁ y₁ x y : F} (h₁ : (curve b).Nonsingular x₁ y₁)
    (h₂ : (curve b).Nonsingular x y) (hne : ¬(x = x₁ ∧ y = y₁)) :
    ∃ c : F, c ≠ 0 ∧ ∀ l : F,
      scale l (gate b x₁ y₁ x y) = jac (Point.some _ _ h₁ + Point.some _ _ h₂) (l * c) := by
  by_cases hx : x = x₁
  · subst hx
    have e₁ := curve_equation_iff.mp h₁.left
    have e₂ := curve_equation_iff.mp h₂.left
    have hy : y ≠ y₁ := fun h => hne ⟨rfl, h⟩
    have hsq : (y - y₁) * (y + y₁) = 0 := by linear_combination e₂ - e₁
    have hy' : y = -y₁ :=
      eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp hsq).resolve_left (sub_ne_zero.mpr hy))
    subst hy'
    refine ⟨2 * y₁, fun h => hy (by linear_combination -h), fun l => ?_⟩
    rw [add_eq_zero_of_neg h₁ h₂ rfl rfl, jac_zero, gate_neg h₁.left]
    apply vec3_ext
    · simp only [Matrix.cons_val_zero]
      ring
    · simp only [Matrix.cons_val_one, Matrix.cons_val_zero]
      ring
    · simp
  · obtain ⟨h₃, hsum⟩ := gate_add h₁ h₂ hx
    have hz : x - x₁ ≠ 0 := sub_ne_zero.mpr hx
    have hZ : gate b x₁ y₁ x y 2 = x - x₁ := by
      rw [gate_eq]
      rfl
    refine ⟨x - x₁, hz, fun l => ?_⟩
    rw [hsum, jac_some, hZ]
    apply vec3_ext
    · field_simp
    · field_simp
    · rw [hZ]

omit [DecidableEq F] in
/-- Lemma B (d), the gate of a 0 bit: the scaled gate is the Jacobian triple of the mask. -/
theorem scale_gate₀ {b x₁ y₁ : F} (h₁ : (curve b).Nonsingular x₁ y₁) (x y l : F) :
    scale l (gate₀ x₁ y₁ x y) = jac (Point.some _ _ h₁) l := by
  rw [gate₀_eq, jac_some]
  apply vec3_ext
  · rfl
  · rfl
  · simp

omit [DecidableEq F] in
/-- Lemma B (d): a Jacobian triple with a nonzero parameter determines the point and the
parameter. -/
theorem jac_injective {b : F} {P P' : (curve b).Point} {μ μ' : F} (hμ : μ ≠ 0) (hμ' : μ' ≠ 0)
    (h : jac P μ = jac P' μ') : P = P' ∧ μ = μ' := by
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  have h2 := congrFun h 2
  rcases P with _ | ⟨x, y, hP⟩ <;> rcases P' with _ | ⟨x', y', hP'⟩ <;>
    simp only [jac, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons] at h0 h1 h2
  · refine ⟨rfl, ?_⟩
    have : (μ - μ') * μ' ^ 2 = 0 := by linear_combination h1 - μ * h0
    exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_right (pow_ne_zero 2 hμ'))
  · exact absurd h2.symm hμ'
  · exact absurd h2 hμ
  · subst h2
    obtain rfl : x = x' := mul_left_cancel₀ (pow_ne_zero 2 hμ) h0
    obtain rfl : y = y' := mul_left_cancel₀ (pow_ne_zero 3 hμ) h1
    exact ⟨rfl, rfl⟩

omit [DecidableEq F] in
/-- Lemma B (d): `l ↦ l * c` is a bijection of the nonzero elements. -/
theorem mul_right_bijective_ne_zero {c : F} (hc : c ≠ 0) :
    Function.Bijective fun l : {l : F // l ≠ 0} =>
      (⟨l * c, mul_ne_zero l.2 hc⟩ : {l : F // l ≠ 0}) := by
  constructor
  · intro l l' h
    exact Subtype.ext (mul_right_cancel₀ hc (congrArg Subtype.val h))
  · rintro ⟨m, hm⟩
    exact ⟨⟨m / c, div_ne_zero hm hc⟩, Subtype.ext (div_mul_cancel₀ m hc)⟩

/-- Where characteristics 2 and 3 are excluded: every point of the curve is nonsingular. -/
theorem nonsingular_of_equation {b x y : F} (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0) (hb : b ≠ 0)
    (h : (curve b).Equation x y) : (curve b).Nonsingular x y := by
  have e := curve_equation_iff.mp h
  rw [nonsingular_iff]
  refine ⟨h, ?_⟩
  by_contra hcon
  simp only [not_or, not_not] at hcon
  obtain ⟨hX, hY⟩ := hcon
  have hx : x = 0 := by
    have : 3 * x ^ 2 = 0 := by simpa using hX.symm
    simpa [h3] using this
  have hy : y = 0 := by
    have : 2 * y = 0 := by linear_combination hY
    simpa [h2] using this
  subst hx hy
  apply hb
  linear_combination -e

end Field

end BabeCofactor
