//! BABE's cryptography (ePrint 2026/065; the section, theorem and lemma
//! numbers cited in this crate are those of its revision of 2026-10-05,
//! and earlier revisions number some differently; agent notes:
//! docs/BABE_GADGET_PLAN.md, step 4): the witness encryption for Groth16
//! and the garbled circuit that computes its `ct_prove = r·π1` from π1's
//! bits, its Boolean part built over the curve's base field in gates
//! ([`circuit`]). On BN254 or BLS12-381 ([`Suite`]), a backend each.
//!
//! The verifier (the hub) garbles with a fresh `r` and encrypts `msg`
//! under the contract's statement; the prover (Alice) signs π1, is given
//! its labels, evaluates, and decrypts `msg` if and only if she holds a
//! valid proof for the statement.
//!
//! The setup is checked by cut-and-choose ([`setup`]; both sides of it,
//! [`opening`]), the instances' input secrets shared ([`vsss`]) so that
//! one set revealed on chain opens every kept instance; the garbler
//! reveals it in `challenge_assert` by completing the prover's adaptor
//! pre-signatures ([`reveal`]). Here the roles are swapped ([`graph`]):
//! Alice garbles and the hub proves (the
//! mock statement, [`statement`]); the transactions, on `lichen_contract`,
//! are [`graph`]'s: an L2's front, then BABE's tail.

mod bls12_381;
mod bn254;
pub mod circuit;
pub mod graph;
pub mod hexbytes;
pub mod opening;
pub mod reveal;
pub mod risc0;
pub mod setup;
pub mod sp1;
pub mod statement;
mod suite;
pub mod vsss;

pub use suite::Suite;
