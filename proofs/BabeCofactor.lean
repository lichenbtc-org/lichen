import BabeCofactor.Masks
import BabeCofactor.Gate
import BabeCofactor.CoeffsVectors
import BabeCofactor.Axioms

/-!
# The cofactor lemmas of the BABE garbled circuit on BLS12-381

`Masks` is Lemma A (the masks and the integer scalar), `Gate` is Lemma B (the addition done in
gates), `CoeffsVectors` ties the matrix of Lemma B to the Rust code, `Shifts` has two bijections of
the hash shifts, and `Axioms` checks the axioms of them all. `docs/BLS12_381.md` says what they are
for.
-/
