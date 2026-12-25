import Mathlib.Tactic

namespace BabeCofactor

variable {A : Type*} [AddCommGroup A]

def entryEquiv (d : A) (u : Bool) : A × A ≃ A × A where
  toFun s := (d + s.1 - s.2, if u then s.2 + (d + s.1 - s.2) else s.1)
  invFun v := if u then (v.2 - d, v.2 - v.1) else (v.2, d + v.2 - v.1)
  left_inv := by
    rintro ⟨a, b⟩
    cases u <;> simp
  right_inv := by
    rintro ⟨a, b⟩
    cases u <;> simp

theorem entryEquiv_term (d : A) (u : Bool) (s : A × A) :
    (entryEquiv d u s).2 = s.1 + (if u then d else 0) := by
  cases u <;> simp [entryEquiv]
  abel

variable {ι : Type*} [Fintype ι]

def pivotEquiv (t : A) : A × (ι → A) ≃ A × (ι → A) where
  toFun v := (t - v.1 - ∑ i, v.2 i, v.2)
  invFun v := (t - v.1 - ∑ i, v.2 i, v.2)
  left_inv := by
    rintro ⟨a, b⟩
    simp
    abel
  right_inv := by
    rintro ⟨a, b⟩
    simp
    abel

end BabeCofactor
