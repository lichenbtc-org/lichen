//! The cut-and-choose's shared parts (BABE; agent notes:
//! docs/BABE_GADGET_PLAN.md), as the hub-proves opening uses them
//! ([`crate::hp`]): an opened instance, the network's cut-and-choose, the
//! dealing's and the shares' encodings; and what a dispute reads off the
//! chain: a link's arguments, `assert`'s proof.

use anyhow::{ensure, Context, Result};
use lichen_babe::opening;
pub use lichen_babe::opening::soundness;
use lichen_babe::setup::{Secret, VALUES};
use lichen_babe::statement::Proof;
use lichen_babe::vsss::Dealing;
use lichen_babe::Suite;
use serde::{Deserialize, Serialize};

use crate::Net;

/// An opened instance: its index, seed and secrets (hex), on the wire
/// ([`lichen_babe::opening::Opened`]).
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct Opened {
    pub i: u32,
    pub seed: String,
    pub shares: String,
}

impl Opened {
    pub fn of(o: &opening::Opened) -> Opened {
        Opened { i: o.i, seed: hex::encode(o.seed), shares: shares_to_hex(&o.shares) }
    }
    /// It, of a contract of `suite`.
    pub fn read(&self, suite: Suite) -> Result<opening::Opened> {
        let seed = hex::decode(&self.seed)?.try_into().map_err(|_| anyhow::anyhow!("a seed of other than 32 bytes"))?;
        Ok(opening::Opened { i: self.i, seed, shares: shares_from_hex(suite, &self.shares)? })
    }
}

/// The cut-and-choose on a network: `N` instances, `M` kept. BABE's
/// smallest point with secret sharing, (78, 10): a cheating garbler
/// escapes with odds of 1 in `C(78, 10)`, about 2^40. Regtest's tests keep
/// 2 of 4. Fixed, not the hub's choice: the dealing is drawn from the
/// contract's seed and journal alone, so an opening resumed with another
/// `N` would open shares of other polynomials from the same draw, and
/// with the first opening's, solve for the whole dealing.
pub fn cut_and_choose(net: Net) -> (u32, u32) {
    match net {
        Net::Regtest => (4, 2),
        _ => (78, 10),
    }
}

pub fn dealing_to_hex(d: &Dealing) -> String {
    use k256::elliptic_curve::sec1::ToEncodedPoint;
    let mut v = Vec::new();
    for poly in &d.commitments {
        for coeffs in poly {
            for p in coeffs {
                v.extend_from_slice(p.to_affine().to_encoded_point(true).as_bytes());
            }
        }
    }
    hex::encode(v)
}

/// The dealing of `hex` for `suite`'s digits of polynomials of `degree`.
pub fn dealing_from_hex(suite: Suite, h: &str, degree: usize) -> Result<Dealing> {
    use k256::elliptic_curve::sec1::FromEncodedPoint;
    let b = hex::decode(h)?;
    ensure!(b.len() == suite.digits() * VALUES * (degree + 1) * 33, "a dealing of {} bytes", b.len());
    let mut points = b.chunks(33).map(|c| {
        let e = k256::EncodedPoint::from_bytes(c).ok().context("a point's encoding")?;
        Option::<k256::AffinePoint>::from(k256::AffinePoint::from_encoded_point(&e)).map(k256::ProjectivePoint::from).context("not a point")
    });
    let mut commitments = Vec::with_capacity(suite.digits());
    for _ in 0..suite.digits() {
        let mut poly: [Vec<k256::ProjectivePoint>; VALUES] = Default::default();
        for c in poly.iter_mut() {
            *c = (0..=degree).map(|_| points.next().expect("counted")).collect::<Result<_>>()?;
        }
        commitments.push(poly);
    }
    Ok(Dealing { commitments })
}

pub fn shares_to_hex(s: &[[Secret; VALUES]]) -> String {
    hex::encode(s.iter().flatten().flatten().copied().collect::<Vec<u8>>())
}

pub fn shares_from_hex(suite: Suite, h: &str) -> Result<Vec<[Secret; VALUES]>> {
    let b = hex::decode(h)?;
    ensure!(b.len() == suite.digits() * VALUES * 32, "shares of {} bytes", b.len());
    Ok(b.chunks(VALUES * 32).map(|d| core::array::from_fn(|v| d[32 * v..32 * v + 32].try_into().expect("32"))).collect())
}

/// A link's witness arguments below both signatures, consumption order.
pub fn link_args(tx: &bitcoin::Transaction) -> Vec<Vec<u8>> {
    lichen_btc::witness::witness_args_consumption_order(&tx.input[0].witness).into_iter().skip(2).collect()
}

/// π1's signature as `assert` posted it: what her challenge copies.
pub enum Signed {
    /// A preimage a digit.
    Lamport(Vec<lichen_babe::reveal::Preimage>),
    /// A Winternitz signature, as the script read it (canonical).
    Wots(lichen_wots::WotsSig),
}

/// What `assert` put on chain: π1, signed. π2 and π3 the hub hands over
/// off chain ([`crate::ProofParts`]).
pub struct Asserted {
    pub digits: Vec<u8>,
    pub bits: Vec<bool>,
    pub signed: Signed,
}

impl Asserted {
    /// π1 from `assert`'s arguments (below both signatures, [`link_args`]),
    /// as its leaf under `pi1` reads them.
    pub fn read(pi1: &lichen_babe::graph::Pi1, args: &[Vec<u8>]) -> Result<Asserted> {
        use lichen_babe::graph::{Graph, Pi1};
        let digits = pi1.read(args).context("π1 signed under the hub's key")?;
        let signed = match pi1 {
            Pi1::Lamport(_) => {
                let suite = pi1.suite().context("π1's key is of no curve")?;
                let signed = Graph::read_assert(suite, args).context("assert's arguments")?;
                Signed::Lamport(signed.iter().map(|a| a[..].try_into().context("a preimage's length")).collect::<Result<_>>()?)
            }
            Pi1::Wots(pk) => Signed::Wots(lichen_babe::reveal::read_wots(pk, args).context("a Winternitz signature")?),
        };
        let bits = digits.iter().flat_map(|v| [v & 1 == 1, v & 2 == 2]).collect();
        Ok(Asserted { digits, bits, signed })
    }

    /// `challenge_assert`'s witness: π1's signature copied, then her
    /// completions `sigs` of the hub's pre-signatures.
    pub fn challenge_wire(&self, sigs: &[bitcoin::secp256k1::schnorr::Signature]) -> Vec<Vec<u8>> {
        lichen_babe::graph::Graph::challenge_wire(match &self.signed {
            Signed::Lamport(preimages) => lichen_babe::reveal::reveal_args(preimages, sigs),
            Signed::Wots(sig) => lichen_babe::reveal::reveal_args_wots(sig, sigs),
        })
    }

    /// The whole proof, π1 the chain's and π2 and π3 `pi2` and `pi3` (as
    /// the hub hands them over), if they are points of the contract's
    /// `suite`.
    pub fn proof(&self, suite: Suite, pi2: &[u8], pi3: &[u8]) -> Option<Proof> {
        lichen_babe::statement::proof_of(suite, &self.bits, pi2, pi3)
    }

    /// The proof the hub answers a challenge on: `own`, the one it made
    /// and asserted, if it is of the π1 on chain. The chain carries no π2
    /// and π3 to fall back on.
    pub fn answered_on(&self, own: Option<Proof>) -> Option<Proof> {
        own.filter(|p| p.pi1_bits() == self.bits)
    }
}

#[cfg(test)]
mod tests {
    use super::{Asserted, Signed};
    use lichen_babe::statement::{mock_prove, pi23_to_bytes, Kind, Proof};
    use lichen_babe::Suite;

    fn asserted(proof: &Proof) -> Asserted {
        let bits = proof.pi1_bits();
        let digits = lichen_babe::setup::digits(&bits);
        Asserted { digits, bits, signed: Signed::Lamport(vec![]) }
    }

    fn answered_on_the_hubs_own_proof(suite: Suite) {
        let proof = mock_prove(suite, b"journal");
        let on_chain = asserted(&proof);
        assert_eq!(on_chain.answered_on(Some(proof.clone())), Some(proof.clone()));
        assert_eq!(on_chain.answered_on(None), None);
        // Another π1 than the one asserted (say, of another journal): none.
        let other = mock_prove(suite, b"another journal");
        assert_eq!(on_chain.answered_on(Some(other)), None);
    }

    #[test]
    fn a_challenge_is_answered_on_the_hubs_own_proof_of_the_asserted_pi1() {
        answered_on_the_hubs_own_proof(Suite::Bn254);
    }

    #[test]
    fn a_challenge_is_answered_on_the_hubs_own_proof_of_the_asserted_pi1_on_bls12_381() {
        answered_on_the_hubs_own_proof(Suite::Bls12_381);
    }

    fn the_whole_proof(suite: Suite) {
        let proof = mock_prove(suite, b"journal");
        let on_chain = asserted(&proof);
        let (pi2, pi3) = pi23_to_bytes(&proof);
        assert_eq!(on_chain.proof(suite, &pi2, &pi3), Some(proof.clone()));
        // Of another proof: no point mismatch, but another proof, which
        // does not verify.
        let (pi2, pi3) = pi23_to_bytes(&mock_prove(suite, b"another journal"));
        let mixed = on_chain.proof(suite, &pi2, &pi3).unwrap();
        assert!(!Kind::Mock(suite).verify(b"journal", &mixed));
        // None handed over: no proof.
        assert_eq!(on_chain.proof(suite, &[], &[]), None);
    }

    #[test]
    fn the_whole_proof_is_the_chains_pi1_and_the_hubs_pi2_and_pi3() {
        the_whole_proof(Suite::Bn254);
    }

    #[test]
    fn the_whole_proof_is_the_chains_pi1_and_the_hubs_pi2_and_pi3_on_bls12_381() {
        the_whole_proof(Suite::Bls12_381);
    }
}
