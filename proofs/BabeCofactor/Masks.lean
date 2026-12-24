import Mathlib.Algebra.BigOperators.Fin
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic

/-!
# Lemma A: masks and the integer scalar lift

For a commutative group `A`, bits `r` spelling the integer `R = Σ 2^i r_i`, and `π : A`, the map
`ρ ↦ (r_i • π + ρ_i)_i` is a bijection from the tuples of weighted sum `0` onto the tuples of
weighted sum `R • π`. The counting statements bound the fraction of tuples that a constraint on
single coordinates removes, and the last section is the cofactor corollary: when `h • A` is killed
by `q`, the multiple `(h * s) • π` depends on `s` modulo `q` only and is a multiple of the part of
`π` of order dividing `q`.
-/

namespace BabeCofactor

variable {A : Type*} [AddCommGroup A] {n : ℕ}

/-- `w(Q) = Σ 2^i • Q_i`. -/
def wsum (Q : Fin n → A) : A := ∑ i : Fin n, 2 ^ (i : ℕ) • Q i

/-- The integer the bits spell, `R = Σ 2^i r_i`. -/
def scalar (r : Fin n → Bool) : ℕ := ∑ i : Fin n, 2 ^ (i : ℕ) * (r i).toNat

/-- `τ(ρ) = (r_i • π + ρ_i)_i`. -/
def shift (r : Fin n → Bool) (π : A) (ρ : Fin n → A) : Fin n → A :=
  fun i => (r i).toNat • π + ρ i

theorem wsum_add (Q Q' : Fin n → A) : wsum (Q + Q') = wsum Q + wsum Q' := by
  simp [wsum, smul_add, Finset.sum_add_distrib]

/-- `wsum` as an additive homomorphism. -/
def wsumHom : (Fin n → A) →+ A where
  toFun := wsum
  map_zero' := by simp [wsum]
  map_add' := wsum_add

theorem wsum_single (i : Fin n) (a : A) : wsum (Pi.single i a) = 2 ^ (i : ℕ) • a := by
  rw [wsum, Finset.sum_eq_single i]
  · rw [Pi.single_eq_same]
  · intro j _ hj
    rw [Pi.single_eq_of_ne hj, smul_zero]
  · intro h
    exact absurd (Finset.mem_univ i) h

theorem wsum_shift (r : Fin n → Bool) (π : A) (ρ : Fin n → A) :
    wsum (shift r π ρ) = scalar r • π + wsum ρ := by
  simp only [wsum, shift, scalar, smul_add, Finset.sum_add_distrib, Finset.sum_smul, mul_smul]

/-- Lemma A (a): the bijection, whose underlying map is `shift r π`. -/
def maskEquiv (r : Fin n → Bool) (π : A) :
    {ρ : Fin n → A // wsum ρ = 0} ≃ {Q : Fin n → A // wsum Q = scalar r • π} where
  toFun ρ := ⟨shift r π ρ, by rw [wsum_shift, ρ.2, add_zero]⟩
  invFun Q := ⟨fun i => Q.1 i - (r i).toNat • π, by
    have h := wsum_shift r π (fun i => Q.1 i - (r i).toNat • π)
    have h' : shift r π (fun i => Q.1 i - (r i).toNat • π) = Q.1 := by
      funext i
      simp [shift]
    rw [h', Q.2] at h
    exact left_eq_add.mp h⟩
  left_inv ρ := by
    apply Subtype.ext
    funext i
    simp [shift]
  right_inv Q := by
    apply Subtype.ext
    funext i
    simp [shift]

theorem maskEquiv_apply (r : Fin n → Bool) (π : A) (ρ : {ρ : Fin n → A // wsum ρ = 0}) :
    (maskEquiv r π ρ : Fin n → A) = shift r π ρ :=
  rfl

/-- Lemma A (b): nonzero masks correspond to tuples avoiding `r_i • π`. -/
theorem maskEquiv_ne_zero_iff (r : Fin n → Bool) (π : A) (ρ : {ρ : Fin n → A // wsum ρ = 0}) :
    (∀ i, (ρ : Fin n → A) i ≠ 0) ↔ ∀ i, (maskEquiv r π ρ : Fin n → A) i ≠ (r i).toNat • π := by
  simp [maskEquiv_apply, shift]

/-- The fibers of a surjective homomorphism of finite groups all have `|G| / |H|` elements. -/
theorem card_fiber_mul {G H : Type*} [AddCommGroup G] [AddCommGroup H] [Finite G] (f : G →+ H)
    (hf : Function.Surjective f) (y : H) :
    Nat.card {x : G // f x = y} * Nat.card H = Nat.card G := by
  have : Finite H := Finite.of_surjective f hf
  have : Fintype H := Fintype.ofFinite H
  have key : ∀ y' : H, Nat.card {x : G // f x = y'} = Nat.card {x : G // f x = y} := by
    intro y'
    obtain ⟨d, hd⟩ := hf (y - y')
    refine Nat.card_congr
      ⟨fun x => ⟨x.1 + d, by rw [map_add, x.2, hd, add_sub_cancel]⟩,
        fun x => ⟨x.1 - d, by rw [map_sub, x.2, hd, sub_sub_cancel]⟩, fun x => ?_, fun x => ?_⟩
    · exact Subtype.ext (add_sub_cancel_right _ _)
    · exact Subtype.ext (sub_add_cancel _ _)
  calc Nat.card {x : G // f x = y} * Nat.card H
      = ∑ _y' : H, Nat.card {x : G // f x = y} := by
        rw [Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card, smul_eq_mul, mul_comm]
    _ = ∑ y' : H, Nat.card {x : G // f x = y'} := Finset.sum_congr rfl fun y' _ => (key y').symm
    _ = Nat.card (Σ y' : H, {x : G // f x = y'}) := Nat.card_sigma.symm
    _ = Nat.card G := Nat.card_congr (Equiv.sigmaFiberEquiv f)

omit [AddCommGroup A] in
theorem card_tuples [Finite A] (m : ℕ) : Nat.card (Fin m → A) = Nat.card A ^ m := by
  rw [Nat.card_fun, Nat.card_fin]

/-- Lemma A (a): every fiber of `wsum` has `|A|^(n-1)` elements. -/
theorem card_fiber [Finite A] (P : A) :
    Nat.card {Q : Fin (n + 1) → A // wsum Q = P} = Nat.card A ^ n := by
  have hsurj : Function.Surjective (wsumHom : (Fin (n + 1) → A) →+ A) := fun a =>
    ⟨Pi.single 0 a, by
      change wsum (Pi.single 0 a) = a
      rw [wsum_single]
      simp⟩
  have h := card_fiber_mul (wsumHom : (Fin (n + 1) → A) →+ A) hsurj P
  rw [card_tuples, pow_succ] at h
  exact Nat.eq_of_mul_eq_mul_right Nat.card_pos h

/-- Lemma A (b): in a group of odd order, fixing one coordinate of a fiber leaves `|A|^(n-2)`
elements. -/
theorem card_slice [Finite A] (hodd : Odd (Nat.card A)) (P c : A) (i : Fin (n + 2)) :
    Nat.card {Q : Fin (n + 2) → A // wsum Q = P ∧ Q i = c} = Nat.card A ^ n := by
  let g : (Fin (n + 2) → A) →+ A × A := wsumHom.prod (Pi.evalAddMonoidHom (fun _ => A) i)
  have hg : ∀ Q, g Q = (wsum Q, Q i) := fun _ => rfl
  obtain ⟨j, hj⟩ : ∃ j : Fin (n + 2), j ≠ i := by
    by_cases hi : i = 0
    · exact ⟨1, by simp [hi]⟩
    · exact ⟨0, fun h => hi h.symm⟩
  have hcop : (Nat.card A).Coprime (2 ^ (j : ℕ)) := (Nat.coprime_two_right.mpr hodd).pow_right _
  have hsurj : Function.Surjective g := by
    rintro ⟨a, b⟩
    obtain ⟨d, hd⟩ := (nsmulCoprime hcop).surjective (a - 2 ^ (i : ℕ) • b)
    rw [nsmulCoprime_apply] at hd
    refine ⟨Pi.single i b + Pi.single j d, ?_⟩
    rw [hg, wsum_add, wsum_single, wsum_single, hd, add_sub_cancel, Pi.add_apply,
      Pi.single_eq_same, Pi.single_eq_of_ne hj.symm, add_zero]
  have h := card_fiber_mul g hsurj (P, c)
  rw [card_tuples, Nat.card_prod, pow_succ, pow_succ, mul_assoc] at h
  have hpos : 0 < Nat.card A * Nat.card A := Nat.mul_pos Nat.card_pos Nat.card_pos
  rw [← Nat.eq_of_mul_eq_mul_right hpos h]
  exact Nat.card_congr (Equiv.subtypeEquivRight fun Q => by rw [hg, Prod.mk.injEq])

/-- Lemma A (b): the union bound over a set `B` of forbidden (index, value) pairs. -/
theorem card_excluded_le [Finite A] (hodd : Odd (Nat.card A)) (P : A)
    (B : Finset (Fin (n + 2) × A)) :
    Nat.card {Q : Fin (n + 2) → A // wsum Q = P ∧ ∃ p ∈ B, Q p.1 = p.2} * Nat.card A
      ≤ B.card * Nat.card {Q : Fin (n + 2) → A // wsum Q = P} := by
  classical
  have key : Nat.card {Q : Fin (n + 2) → A // wsum Q = P ∧ ∃ p ∈ B, Q p.1 = p.2}
      ≤ B.card * Nat.card A ^ n := by
    induction B using Finset.induction_on with
    | empty => simp
    | insert p B hp ih =>
      have hsub : {Q : Fin (n + 2) → A | wsum Q = P ∧ ∃ p' ∈ insert p B, Q p'.1 = p'.2} ⊆
          {Q | wsum Q = P ∧ ∃ p' ∈ B, Q p'.1 = p'.2} ∪ {Q | wsum Q = P ∧ Q p.1 = p.2} := by
        rintro Q ⟨hQ, p', hp', hQp⟩
        rcases Finset.mem_insert.mp hp' with rfl | hp'
        · exact Or.inr ⟨hQ, hQp⟩
        · exact Or.inl ⟨hQ, p', hp', hQp⟩
      have hslice : Set.ncard {Q : Fin (n + 2) → A | wsum Q = P ∧ Q p.1 = p.2} = Nat.card A ^ n :=
        (Nat.card_coe_set_eq _).symm.trans (card_slice hodd P p.2 p.1)
      have ih' : Set.ncard {Q : Fin (n + 2) → A | wsum Q = P ∧ ∃ p' ∈ B, Q p'.1 = p'.2}
          ≤ B.card * Nat.card A ^ n := (Nat.card_coe_set_eq _).symm.trans_le ih
      rw [Finset.card_insert_of_notMem hp, add_mul, one_mul]
      calc Nat.card {Q : Fin (n + 2) → A // wsum Q = P ∧ ∃ p' ∈ insert p B, Q p'.1 = p'.2}
          = Set.ncard {Q : Fin (n + 2) → A | wsum Q = P ∧ ∃ p' ∈ insert p B, Q p'.1 = p'.2} :=
            Nat.card_coe_set_eq
              {Q : Fin (n + 2) → A | wsum Q = P ∧ ∃ p' ∈ insert p B, Q p'.1 = p'.2}
        _ ≤ Set.ncard ({Q : Fin (n + 2) → A | wsum Q = P ∧ ∃ p' ∈ B, Q p'.1 = p'.2} ∪
              {Q | wsum Q = P ∧ Q p.1 = p.2}) := Set.ncard_le_ncard hsub (Set.toFinite _)
        _ ≤ Set.ncard {Q : Fin (n + 2) → A | wsum Q = P ∧ ∃ p' ∈ B, Q p'.1 = p'.2} +
              Set.ncard {Q : Fin (n + 2) → A | wsum Q = P ∧ Q p.1 = p.2} := Set.ncard_union_le _ _
        _ ≤ B.card * Nat.card A ^ n + Nat.card A ^ n := by
          rw [hslice]
          exact Nat.add_le_add_right ih' _
  calc Nat.card {Q : Fin (n + 2) → A // wsum Q = P ∧ ∃ p ∈ B, Q p.1 = p.2} * Nat.card A
      ≤ B.card * Nat.card A ^ n * Nat.card A := Nat.mul_le_mul_right _ key
    _ = B.card * Nat.card {Q : Fin (n + 2) → A // wsum Q = P} := by
      rw [card_fiber, pow_succ, mul_assoc]

/-- Lemma A (b), as used: among the mask tuples of weighted sum `0`, those with a zero coordinate
are at most a fraction `n / |A|`. -/
theorem card_zero_mask_le [Finite A] (hodd : Odd (Nat.card A)) :
    Nat.card {ρ : Fin (n + 2) → A // wsum ρ = 0 ∧ ∃ i, ρ i = 0} * Nat.card A
      ≤ (n + 2) * Nat.card {ρ : Fin (n + 2) → A // wsum ρ = 0} := by
  classical
  have h := card_excluded_le hodd (0 : A) (Finset.univ.image fun i : Fin (n + 2) => (i, (0 : A)))
  have hB : (Finset.univ.image fun i : Fin (n + 2) => (i, (0 : A))).card ≤ n + 2 := by
    refine Finset.card_image_le.trans ?_
    rw [Finset.card_univ, Fintype.card_fin]
  have hcongr : Nat.card {ρ : Fin (n + 2) → A // wsum ρ = 0 ∧ ∃ i, ρ i = 0} =
      Nat.card {ρ : Fin (n + 2) → A // wsum ρ = 0 ∧
        ∃ p ∈ Finset.univ.image fun i : Fin (n + 2) => (i, (0 : A)), ρ p.1 = p.2} :=
    Nat.card_congr (Equiv.subtypeEquivRight fun ρ => by simp)
  rw [hcongr]
  exact h.trans (Nat.mul_le_mul_right _ hB)

/-- Lemma A (d), second example: on a point of order dividing `l`, the multiple by `r` is the
multiple by `r % l`. -/
theorem smul_eq_mod_smul {l : ℕ} {π : A} (hl : l • π = 0) (r : ℕ) : r • π = (r % l) • π := by
  conv_lhs => rw [← Nat.mod_add_div r l]
  rw [add_smul, mul_comm, mul_smul, hl, smul_zero, add_zero]

theorem smul_congr_of_modEq {q : ℕ} {a : A} (ha : q • a = 0) {k k' : ℕ} (hk : k ≡ k' [MOD q]) :
    k • a = k' • a := by
  rw [smul_eq_mod_smul ha k, smul_eq_mod_smul ha k', show k % q = k' % q from hk]

/-- The G1 part: `h' • (h • π)`. -/
def g1Part (h h' : ℕ) (π : A) : A := h' • h • π

/-- Lemma A (c): `(h * s) • π` depends on `s` modulo `q` only. -/
theorem lift_smul_congr {h q : ℕ} (H3 : ∀ a : A, q • h • a = 0) (π : A) {s s' : ℕ}
    (hs : s ≡ s' [MOD q]) : (h * s) • π = (h * s') • π := by
  rw [mul_comm h s, mul_comm h s', mul_smul, mul_smul]
  exact smul_congr_of_modEq (H3 π) hs

/-- Lemma A (c): the G1 part is killed by `q`. -/
theorem q_smul_g1Part {h h' q : ℕ} (H3 : ∀ a : A, q • h • a = 0) (π : A) :
    q • g1Part h h' π = 0 := by
  rw [g1Part, smul_comm, H3, smul_zero]

/-- Lemma A (c): what `π` has beyond its G1 part is killed by `h`. -/
theorem h_smul_sub_g1Part {h h' q : ℕ} (H2 : h * h' ≡ 1 [MOD q]) (H3 : ∀ a : A, q • h • a = 0)
    (π : A) : h • (π - g1Part h h' π) = 0 := by
  have h1 : h • h' • h • π = h • π := by
    rw [← mul_smul, smul_congr_of_modEq (H3 π) H2, one_smul]
  rw [smul_sub, g1Part, h1, sub_self]

/-- Lemma A (c): the G1 part of a point killed by `q` is the point. -/
theorem g1Part_of_torsion {h h' q : ℕ} (H2 : h * h' ≡ 1 [MOD q]) {a : A} (ha : q • a = 0) :
    g1Part h h' a = a := by
  rw [g1Part, ← mul_smul, mul_comm, smul_congr_of_modEq ha H2, one_smul]

/-- Lemma A (c): the multiple by the lifted integer `h * s` is the multiple of the G1 part by any
`r ≡ h * s` modulo `q`. -/
theorem lift_smul_eq_smul_g1Part {h h' q : ℕ} (H2 : h * h' ≡ 1 [MOD q])
    (H3 : ∀ a : A, q • h • a = 0) (π : A) {r s : ℕ} (hr : r ≡ h * s [MOD q]) :
    (h * s) • π = r • g1Part h h' π := by
  have h1 : h • h' • h • π = h • π := by
    rw [← mul_smul, smul_congr_of_modEq (H3 π) H2, one_smul]
  rw [smul_congr_of_modEq (q_smul_g1Part H3 π) hr, g1Part, mul_comm h s, mul_smul, mul_smul, h1]

/-- Lemma A (c), as used: the masked tuples for the bits of `h * s` are the tuples of weighted sum
`r • g1Part π`. -/
theorem wsum_eq_iff_of_lift {h h' q : ℕ} (H2 : h * h' ≡ 1 [MOD q]) (H3 : ∀ a : A, q • h • a = 0)
    (bits : Fin n → Bool) {r s : ℕ} (hbits : scalar bits = h * s) (hr : r ≡ h * s [MOD q]) (π : A)
    (Q : Fin n → A) : wsum Q = scalar bits • π ↔ wsum Q = r • g1Part h h' π := by
  rw [hbits, lift_smul_eq_smul_g1Part H2 H3 π hr]

/-- Lemma A (d), first example: with masks in a subgroup `G` and `π ∉ G`, membership of `Q_i` in
`G` is the bit. -/
theorem masked_mem_subgroup_iff (G : AddSubgroup A) {π ρ : A} (hρ : ρ ∈ G) (hπ : π ∉ G)
    (δ : Bool) : δ.toNat • π + ρ ∈ G ↔ δ = false := by
  cases δ
  · simpa using hρ
  · simpa [G.add_mem_cancel_right hρ] using hπ

end BabeCofactor
