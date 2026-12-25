import BabeCofactor.Masks
import BabeCofactor.Gate
import BabeCofactor.CoeffsVectors
import BabeCofactor.Axioms

/-!
# The cofactor lemmas of the BABE garbled circuit on BLS12-381

`Masks` is Lemma A, `Gate` is Lemma B, `CoeffsVectors` ties the matrix of Lemma B to the Rust code,
and `Axioms` checks the axioms, including those of `Shifts` for `docs/BABE_ADAPTIVE_SECURITY.md`.
The cofactor note is `docs/BABE_COFACTOR_LEMMAS.md`.
-/
