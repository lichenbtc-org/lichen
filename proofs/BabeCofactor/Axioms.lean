import BabeCofactor.Masks
import BabeCofactor.Gate
import BabeCofactor.CoeffsVectors
import BabeCofactor.Shifts

/-!
# Axioms of the statements

`#print axioms` on every statement the note quotes. `#guard_msgs` makes the build fail if a proof
comes to depend on anything else, `sorryAx` included.
-/

namespace BabeCofactor

/-- info: 'BabeCofactor.maskEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms maskEquiv

/-- info: 'BabeCofactor.maskEquiv_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms maskEquiv_apply

/-- info: 'BabeCofactor.maskEquiv_ne_zero_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms maskEquiv_ne_zero_iff

/-- info: 'BabeCofactor.card_fiber' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms card_fiber

/-- info: 'BabeCofactor.card_slice' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms card_slice

/-- info: 'BabeCofactor.card_excluded_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms card_excluded_le

/-- info: 'BabeCofactor.card_zero_mask_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms card_zero_mask_le

/-- info: 'BabeCofactor.lift_smul_congr' depends on axioms: [propext] -/
#guard_msgs in
#print axioms lift_smul_congr

/-- info: 'BabeCofactor.q_smul_g1Part' depends on axioms: [propext] -/
#guard_msgs in
#print axioms q_smul_g1Part

/-- info: 'BabeCofactor.h_smul_sub_g1Part' depends on axioms: [propext] -/
#guard_msgs in
#print axioms h_smul_sub_g1Part

/-- info: 'BabeCofactor.g1Part_of_torsion' depends on axioms: [propext] -/
#guard_msgs in
#print axioms g1Part_of_torsion

/-- info: 'BabeCofactor.lift_smul_eq_smul_g1Part' depends on axioms: [propext] -/
#guard_msgs in
#print axioms lift_smul_eq_smul_g1Part

/-- info: 'BabeCofactor.wsum_eq_iff_of_lift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms wsum_eq_iff_of_lift

/-- info: 'BabeCofactor.masked_mem_subgroup_iff' depends on axioms: [propext] -/
#guard_msgs in
#print axioms masked_mem_subgroup_iff

/-- info: 'BabeCofactor.smul_eq_mod_smul' depends on axioms: [propext] -/
#guard_msgs in
#print axioms smul_eq_mod_smul

/-- info: 'BabeCofactor.gate_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms gate_eq

/-- info: 'BabeCofactor.gate₀_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms gate₀_eq

/-- info: 'BabeCofactor.gate_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms gate_add

/-- info: 'BabeCofactor.gate_neg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms gate_neg

/-- info: 'BabeCofactor.add_eq_zero_of_neg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms add_eq_zero_of_neg

/-- info: 'BabeCofactor.gate_self' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms gate_self

/-- info: 'BabeCofactor.gate_eq_zero_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms gate_eq_zero_iff

/-- info: 'BabeCofactor.scale_gate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms scale_gate

/-- info: 'BabeCofactor.scale_gate₀' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms scale_gate₀

/-- info: 'BabeCofactor.jac_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms jac_injective

/-- info: 'BabeCofactor.mul_right_bijective_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms mul_right_bijective_ne_zero

/-- info: 'BabeCofactor.nonsingular_of_equation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms nonsingular_of_equation

/-- info: 'BabeCofactor.coeffs_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms coeffs_map

/-- info: 'BabeCofactor.coeffs₀_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms coeffs₀_map

/-- info: 'BabeCofactor.coeffsVectors_spec' depends on axioms: [propext] -/
#guard_msgs in
#print axioms coeffsVectors_spec

/-- info: 'BabeCofactor.coeffsVectors_points' does not depend on any axioms -/
#guard_msgs in
#print axioms coeffsVectors_points

/-- info: 'BabeCofactor.entryEquiv' depends on axioms: [propext] -/
#guard_msgs in
#print axioms entryEquiv

/-- info: 'BabeCofactor.entryEquiv_term' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms entryEquiv_term

/-- info: 'BabeCofactor.pivotEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms pivotEquiv

end BabeCofactor
