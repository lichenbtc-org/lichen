import BabeCofactor.Gate

/-!
# The matrix of Lemma B at integer points

The entries of `coeffs 4 x₁ y₁` and `coeffs₀ x₁ y₁` over `ℤ` on a small grid, one row a line. The
Rust test `the_matrix_is_the_one_proved_in_lean` reads the rows of this file and compares them with
the garbling code's `coeffs`.
-/

namespace BabeCofactor

/-- The entries of `coeffs` are the same integer polynomials over every ring: the matrix commutes
with ring homomorphisms. -/
theorem coeffs_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (b x₁ y₁ : R) (j : Fin 3)
    (k : Fin 6) : coeffs (f b) (f x₁) (f y₁) j k = f (coeffs b x₁ y₁ j k) := by
  fin_cases j <;> fin_cases k <;> simp [coeffs, map_ofNat]

/-- The same for `coeffs₀`. -/
theorem coeffs₀_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (x₁ y₁ : R) (j : Fin 3)
    (k : Fin 6) : coeffs₀ (f x₁) (f y₁) j k = f (coeffs₀ x₁ y₁ j k) := by
  fin_cases j <;> fin_cases k <;> simp [coeffs₀]

/-- The matrix entries, row by row. -/
def flatten (C : Fin 3 → Fin 6 → ℤ) : List ℤ :=
  (List.finRange 3).flatMap fun j => (List.finRange 6).map fun k => C j k

/-- `(δ, x₁, y₁, entries)`: the 18 entries of `coeffs 4 x₁ y₁` (δ = 1) or `coeffs₀ x₁ y₁` (δ = 0)
over `ℤ`, row by row. -/
def coeffsVectors : List (ℕ × ℤ × ℤ × List ℤ) := [
  (1, 0, 0, [8, 0, 0, 0, 0, 0, 0, 0, -12, 0, 0, 0, 0, 1, 0, 0, 0, 0]),
  (1, 0, 1, [8, 0, -2, 0, 0, 0, 12, 0, -13, 0, 1, 0, 0, 1, 0, 0, 0, 0]),
  (1, 0, 2, [8, 0, -4, 0, 0, 0, 24, 0, -16, 0, 2, 0, 0, 1, 0, 0, 0, 0]),
  (1, 0, 3, [8, 0, -6, 0, 0, 0, 36, 0, -21, 0, 3, 0, 0, 1, 0, 0, 0, 0]),
  (1, 1, 0, [8, 1, 0, 1, 0, 0, 0, 0, -12, 0, 0, -3, -1, 1, 0, 0, 0, 0]),
  (1, 1, 1, [8, 1, -2, 1, 0, 0, 12, 0, -13, 3, 1, -3, -1, 1, 0, 0, 0, 0]),
  (1, 1, 2, [8, 1, -4, 1, 0, 0, 24, 0, -16, 6, 2, -3, -1, 1, 0, 0, 0, 0]),
  (1, 1, 3, [8, 1, -6, 1, 0, 0, 36, 0, -21, 9, 3, -3, -1, 1, 0, 0, 0, 0]),
  (1, 2, 0, [8, 4, 0, 2, 0, 0, 0, 0, -12, 0, 0, -12, -2, 1, 0, 0, 0, 0]),
  (1, 2, 1, [8, 4, -2, 2, 0, 0, 12, 0, -13, 6, 1, -12, -2, 1, 0, 0, 0, 0]),
  (1, 2, 2, [8, 4, -4, 2, 0, 0, 24, 0, -16, 12, 2, -12, -2, 1, 0, 0, 0, 0]),
  (1, 2, 3, [8, 4, -6, 2, 0, 0, 36, 0, -21, 18, 3, -12, -2, 1, 0, 0, 0, 0]),
  (1, 3, 0, [8, 9, 0, 3, 0, 0, 0, 0, -12, 0, 0, -27, -3, 1, 0, 0, 0, 0]),
  (1, 3, 1, [8, 9, -2, 3, 0, 0, 12, 0, -13, 9, 1, -27, -3, 1, 0, 0, 0, 0]),
  (1, 3, 2, [8, 9, -4, 3, 0, 0, 24, 0, -16, 18, 2, -27, -3, 1, 0, 0, 0, 0]),
  (1, 3, 3, [8, 9, -6, 3, 0, 0, 36, 0, -21, 27, 3, -27, -3, 1, 0, 0, 0, 0]),
  (0, 0, 0, [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0]),
  (0, 0, 1, [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0]),
  (0, 1, 0, [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0]),
  (0, 1, 1, [1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0])
]

/-- Each row holds the entries of the matrix defined in `BabeCofactor.Gate`. -/
theorem coeffsVectors_spec : ∀ v ∈ coeffsVectors,
    flatten (if v.1 = 1 then coeffs 4 v.2.1 v.2.2.1 else coeffs₀ v.2.1 v.2.2.1) = v.2.2.2 := by
  decide

/-- The rows are the grid `x₁, y₁ ∈ {0, 1, 2, 3}` for δ = 1 and `x₁, y₁ ∈ {0, 1}` for δ = 0. -/
theorem coeffsVectors_points :
    coeffsVectors.map (fun v => (v.1, v.2.1, v.2.2.1)) =
      ((List.range 4).flatMap fun x => (List.range 4).map fun y => (1, (x : ℤ), (y : ℤ))) ++
        ((List.range 2).flatMap fun x => (List.range 2).map fun y => (0, (x : ℤ), (y : ℤ))) := by
  decide

end BabeCofactor
