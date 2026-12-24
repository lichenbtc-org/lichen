//! Which curve a contract's BABE runs on, and what its dimensions are.

use lichen_wots::WotsParams;

/// The curve of a statement, its proofs, instances and π1 key. A contract
/// is of one suite for its whole life; nothing infers it from encoded
/// bytes.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Suite {
    Bn254,
    Bls12_381,
}

impl Suite {
    /// π1's two-bit digits: the bits of the base field.
    pub const fn digits(self) -> usize {
        match self {
            Suite::Bn254 => crate::bn254::field::BITS,
            Suite::Bls12_381 => crate::bls12_381::field::BITS,
        }
    }

    /// π1's bits, the garbled circuit's input.
    pub const fn input_bits(self) -> usize {
        2 * self.digits()
    }

    /// The bytes of π1's digits as a Winternitz message.
    pub const fn wots_bytes(self) -> u32 {
        match self {
            Suite::Bn254 => 64,
            Suite::Bls12_381 => 96,
        }
    }

    /// The parameters of π1's Winternitz key.
    pub fn wots_params(self) -> WotsParams {
        WotsParams::for_bytes(self.wots_bytes())
    }

    /// The suite whose π1 a key of `params` signs.
    pub(crate) fn of_wots(params: WotsParams) -> Option<Suite> {
        [Suite::Bn254, Suite::Bls12_381].into_iter().find(|s| s.wots_params() == params)
    }
}
