//! The reveal on chain (papers/lichen-babe v0.1.5 §8.5, with the roles
//! swapped, [`crate::graph`]): the hub, the prover, signs π1 in 2-bit
//! digits under a one-time Lamport key in `assert`, and Alice's
//! `challenge_assert` reveals, for each digit, the secret of the value it
//! signed, by completing the hub's adaptor pre-signature.
//!
//! At setup the hub gives Alice, for each digit `d` and value `v`, a
//! pre-signature on `challenge_assert` under a one-time key `A_{d,v}` of
//! its own ([`AdaptorKeys`]), adapted to her dealing's point
//! `f_{d,v}(0)·G` ([`crate::vsss::Dealing::point`]). The leaf
//! ([`reveal_verify`]) reads each digit from the hub's Lamport preimage,
//! which she copies from `assert`, and checks a signature under the key
//! that value selects. She has none but her completion of the hub's
//! pre-signature ([`complete`]), which hands the hub `f_{d,v}(0)`
//! ([`extract`]). Each secret adapts exactly one pre-signature, under a
//! key used for nothing else.
//!
//! Under a Winternitz key ([`WotsKey`], [`crate::graph::Pi1::Wots`]) the
//! hub signs the same digits paired into four-bit ones and a checksum; the
//! leaf ([`wots_reveal_verify`]) verifies the copied signature, checksum
//! included, and splits each digit into the two 2-bit ones it selects keys
//! with. `assert` is 6.5 kvB smaller and `challenge_assert` 5.6 kvB, and π1 can't be forged by
//! hashing a digit forward. The dealing, adaptor keys and pre-signatures
//! are the same. What reads a posted signature must read it as the script
//! does ([`script_digit`]).
//!
//! Two bits a step, so that the leaf's witness fits tapscript's initial
//! stack (1,000 elements, BIP 342): a preimage and a signature a digit,
//! 762 for π1's 381 digits, and the leaf's own two signatures. Bit by bit
//! it would be 1,526.

use k256::elliptic_curve::sec1::ToEncodedPoint;
use lichen_btc::adaptor::{adaptor_complete, adaptor_extract, adaptor_sign, adaptor_verify, AdaptorSig};
use lichen_btc::bitcoin::opcodes::all::*;
use lichen_btc::bitcoin::script::Builder;
use lichen_btc::keys::{xonly, Seed};
use lichen_btc::script::BuilderExt;
use lichen_btc::secp256k1::{schnorr, Keypair, Message, PublicKey, SecretKey, XOnlyPublicKey};
use lichen_btc::{hash160, Hash160};
use lichen_wots::{WotsExt, WotsParams, WotsPublic, WotsSecret, WotsSig};

use crate::setup::{Secret, DIGITS, VALUES};
use crate::vsss::Dealing;

/// A Lamport preimage (`OP_HASH160`).
pub type Preimage = [u8; 20];

/// The prover's (the hub's) one-time Lamport key for π1: four preimages a digit.
pub struct LamportKey(Vec<[Preimage; VALUES]>);

/// Its public half: the preimages' hashes.
#[derive(Clone, Debug, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
pub struct LamportPub(#[serde(with = "crate::hexbytes::vec_rows")] pub Vec<[Hash160; VALUES]>);

impl LamportKey {
    pub fn new(seed: &Seed, digits: usize) -> LamportKey {
        LamportKey((0..digits).map(|d| core::array::from_fn(|v| seed.derive_bytes(&format!("babe/lamport/{d}/{v}"))[..20].try_into().unwrap())).collect())
    }

    pub fn public(&self) -> LamportPub {
        LamportPub(self.0.iter().map(|p| p.map(|x| hash160(&x))).collect())
    }

    /// The signature on `digits`: one preimage a digit.
    pub fn sign(&self, digits: &[u8]) -> Vec<Preimage> {
        assert_eq!(digits.len(), self.0.len(), "a digit a preimage");
        digits.iter().zip(&self.0).map(|(v, p)| p[*v as usize]).collect()
    }
}

impl LamportPub {
    /// The value preimage `p` signs for digit `d`, if any.
    pub fn read(&self, d: usize, p: &[u8]) -> Option<u8> {
        let h = hash160(p);
        self.0.get(d)?.iter().position(|x| *x == h).map(|v| v as u8)
    }

    /// `assert`'s check, digit after digit: each preimage, consumed in
    /// order, is one of its digit's four.
    pub fn verify(&self, b: Builder) -> Builder {
        self.0.iter().fold(b, |b, h| {
            let b = b.push_opcode(OP_HASH160).push_opcode(OP_DUP).push_bytes(&h[0]).push_opcode(OP_EQUAL);
            let b = h[1..3].iter().fold(b, |b, h| b.push_opcode(OP_OVER).push_bytes(h).push_opcode(OP_EQUAL).push_opcode(OP_BOOLOR));
            b.push_opcode(OP_SWAP).push_bytes(&h[3]).push_opcode(OP_EQUAL).push_opcode(OP_BOOLOR).push_opcode(OP_VERIFY)
        })
    }
}

/// The prover's (the hub's) one-time adaptor keys: one a digit and value.
pub struct AdaptorKeys(Vec<[Keypair; VALUES]>);

impl AdaptorKeys {
    pub fn new(seed: &Seed, digits: usize) -> AdaptorKeys {
        AdaptorKeys((0..digits).map(|d| core::array::from_fn(|v| seed.keypair(&format!("babe/adaptor/{d}/{v}")))).collect())
    }

    pub fn public(&self) -> Vec<[XOnlyPublicKey; VALUES]> {
        self.0.iter().map(|k| k.each_ref().map(xonly)).collect()
    }

    /// The pre-signatures on `challenge_assert`'s sighash `msg`, each
    /// adapted to its digit and value's point.
    pub fn presign(&self, msg: &Message, points: &[[PublicKey; VALUES]]) -> Vec<[AdaptorSig; VALUES]> {
        self.0.iter().zip(points).map(|(k, t)| core::array::from_fn(|v| adaptor_sign(&k[v], msg, &t[v]))).collect()
    }
}

/// The dealing's adaptor points, as secp256k1 keys.
pub fn points(dealing: &Dealing) -> Vec<[PublicKey; VALUES]> {
    (0..dealing.commitments.len())
        .map(|d| {
            core::array::from_fn(|v| {
                let p = dealing.point(d, v as u8).to_affine().to_encoded_point(true);
                PublicKey::from_slice(p.as_bytes()).expect("a dealt point is not the identity")
            })
        })
        .collect()
}

/// Alice's check of the hub's pre-signatures, at setup.
pub fn check_presigs(keys: &[[XOnlyPublicKey; VALUES]], msg: &Message, points: &[[PublicKey; VALUES]], presigs: &[[AdaptorSig; VALUES]]) -> bool {
    keys.len() == presigs.len()
        && points.len() == presigs.len()
        && keys.iter().zip(points).zip(presigs).all(|((k, t), s)| (0..VALUES).all(|v| adaptor_verify(&k[v], msg, &t[v], &s[v])))
}

/// `challenge_assert`'s reveal, digit after digit: consuming the hub's
/// preimage then a signature, the preimage selects the key, which the
/// signature must satisfy.
pub fn reveal_verify(b: Builder, lamport: &LamportPub, keys: &[[XOnlyPublicKey; VALUES]]) -> Builder {
    assert_eq!(lamport.0.len(), keys.len(), "a key set a digit");
    lamport.0.iter().zip(keys).fold(b, |b, (h, k)| {
        // OP_HASH160, then for the first three values
        // OP_DUP <h_v> OP_EQUAL OP_IF OP_DROP <A_v> OP_ELSE; the last
        // <h_3> OP_EQUALVERIFY <A_3>, the branches closed
        let b = (0..VALUES - 1).fold(b.push_opcode(OP_HASH160), |b, v| {
            b.push_opcode(OP_DUP).push_bytes(&h[v]).push_opcode(OP_EQUAL).push_opcode(OP_IF).push_opcode(OP_DROP).push_x_only_key(&k[v]).push_opcode(OP_ELSE)
        });
        let b = b.push_bytes(&h[VALUES - 1]).push_opcode(OP_EQUALVERIFY).push_x_only_key(&k[VALUES - 1]);
        (0..VALUES - 1).fold(b, |b, _| b.push_opcode(OP_ENDIF)).push_opcode(OP_CHECKSIGVERIFY)
    })
}

/// Alice's completions of the hub's pre-signatures for `digits`, with their
/// secrets (`Dealer::reveal`).
pub fn complete(presigs: &[[AdaptorSig; VALUES]], digits: &[u8], secrets: &[Secret]) -> Vec<schnorr::Signature> {
    presigs
        .iter()
        .zip(digits)
        .zip(secrets)
        .map(|((s, v), t)| adaptor_complete(&s[*v as usize], &SecretKey::from_slice(t).expect("a dealt secret is a key")))
        .collect()
}

/// The reveal's witness elements, in consumption order.
pub fn reveal_args(preimages: &[Preimage], sigs: &[schnorr::Signature]) -> Vec<Vec<u8>> {
    preimages.iter().zip(sigs).flat_map(|(p, s)| [p.to_vec(), s.as_ref().to_vec()]).collect()
}

/// The secret a digit's completed signature `sig` reveals, for `value`.
fn secret_of(presig: &[AdaptorSig; VALUES], value: u8, sig: &[u8]) -> Option<Secret> {
    Some(adaptor_extract(&presig[value as usize], &schnorr::Signature::from_slice(sig).ok()?)?.secret_bytes())
}

/// The hub's reading of a posted `challenge_assert`: the reveal's elements,
/// in consumption order, give each digit's value and its secret.
pub fn extract(lamport: &LamportPub, presigs: &[[AdaptorSig; VALUES]], args: &[Vec<u8>]) -> Option<(Vec<u8>, Vec<Secret>)> {
    if args.len() != 2 * presigs.len() {
        return None;
    }
    args.chunks(2)
        .zip(presigs)
        .enumerate()
        .map(|(d, (pair, s))| {
            let v = lamport.read(d, &pair[0])?;
            Some((v, secret_of(s, v, &pair[1])?))
        })
        .collect::<Option<Vec<_>>>()
        .map(|vs| vs.into_iter().unzip())
}

// ----- π1 under a Winternitz key -----

/// π1's 381 two-bit digits as a Winternitz message: 190 nibbles
/// (`4·d[2n] + d[2n+1]`), one of `4·d[380]` and one of 0, 96 bytes, high
/// nibble first.
pub const WOTS_BYTES: u32 = 96;
const NIBBLES: usize = DIGITS / 2;

/// The parameters of π1's Winternitz key: 192 message digits and 3 of
/// checksum.
pub fn wots_params() -> WotsParams {
    WotsParams::for_bytes(WOTS_BYTES)
}

fn nibbles_to_msg(digits: &[u8]) -> Vec<u8> {
    let mut nib: Vec<u8> = digits.chunks(2).map(|p| 4 * p[0] + p.get(1).copied().unwrap_or(0)).collect();
    nib.push(0);
    nib.chunks(2).map(|p| (p[0] << 4) | p[1]).collect()
}

/// The prover's (the hub's) one-time Winternitz key for π1, in place of
/// the [`LamportKey`].
pub struct WotsKey(WotsSecret);

impl WotsKey {
    pub fn new(seed: &Seed) -> WotsKey {
        WotsKey(WotsSecret::from_entropy(wots_params(), seed.derive_bytes("babe/wots/pi1")[..32].try_into().unwrap()))
    }

    pub fn public(&self) -> WotsPublic {
        self.0.public()
    }

    /// The signature on `digits` (π1's, each below 4): its witness
    /// elements in consumption order.
    pub fn sign(&self, digits: &[u8]) -> Vec<Vec<u8>> {
        assert!(digits.len() == DIGITS && digits.iter().all(|d| *d < VALUES as u8), "π1's digits");
        self.0.sign(&nibbles_to_msg(digits)).expect("a message of the key's size").consumption_order()
    }
}

/// A signature's digit as the verifying script reads its witness item: a
/// number of at most 4 bytes, little-endian, its sign the last byte's top
/// bit, minimal or not (consensus doesn't require it in tapscript), then
/// `OP_MIN 15`. So `[0x10]` is 15, as are all positives above it, and
/// `[0x80]`, negative zero, is 0. None where the script fails: a negative
/// digit, or an item longer than a number.
///
/// A relayer or a miner can re-encode a digit without changing the txid, so
/// every reader of a posted signature decodes with this.
pub fn script_digit(item: &[u8]) -> Option<u8> {
    let Some((&last, rest)) = item.split_last() else {
        return Some(0);
    };
    if item.len() > 4 {
        return None;
    }
    if last & 0x80 != 0 {
        return (last == 0x80 && rest.iter().all(|b| *b == 0)).then_some(0);
    }
    let value = item.iter().rev().fold(0u32, |v, b| (v << 8) | u32::from(*b));
    Some(value.min(15) as u8)
}

/// The signature `args` (consumption order) is under `pk`, as the script
/// reads it: its digits through [`script_digit`], then every chain and the
/// checksum on them. The signature as the script saw it, so its
/// [`WotsSig::consumption_order`] is the canonical encoding (minimal
/// digits), the one to copy into a challenge.
pub fn read_wots(pk: &WotsPublic, args: &[Vec<u8>]) -> Option<WotsSig> {
    let n = pk.params.total_digits() as usize;
    if pk.params != wots_params() || pk.digits.len() != n || args.len() != 2 * n {
        return None;
    }
    let mut digits = vec![0u8; n];
    let mut hashes = Vec::with_capacity(n);
    for (i, d) in digits.iter_mut().enumerate() {
        let k = 2 * (n - 1 - i);
        *d = script_digit(&args[k])?;
        hashes.push(args[k + 1][..].try_into().ok()?);
    }
    let sig = WotsSig { params: pk.params, hashes, digits };
    pk.verify(&sig).ok()?;
    (sig.digits[NIBBLES].is_multiple_of(VALUES as u8) && sig.digits[NIBBLES + 1] == 0).then_some(sig)
}

/// π1's 381 two-bit digits a signature commits to.
pub fn wots_digits(sig: &WotsSig) -> Vec<u8> {
    sig.digits[..=NIBBLES].iter().flat_map(|n| [n / 4, n % 4]).take(DIGITS).collect()
}

/// `[.., v]` to `[.., keys[v]]`, `v` in 0..4.
fn select(b: Builder, keys: &[XOnlyPublicKey; VALUES]) -> Builder {
    let b = keys.iter().rev().fold(b, |b, k| b.push_x_only_key(k));
    b.push_int(VALUES as i64).push_opcode(OP_ROLL).push_opcode(OP_ROLL).push_opcode(OP_TOALTSTACK).push_opcode(OP_2DROP).push_opcode(OP_DROP).push_opcode(OP_FROMALTSTACK)
}

/// `[.., d]` to `[.., hi, lo]`, `d = 4·hi + lo`, `d` in 0..16.
fn split(b: Builder) -> Builder {
    let b = b.push_opcode(OP_DUP).push_int(4).push_opcode(OP_GREATERTHANOREQUAL);
    let b = b.push_opcode(OP_OVER).push_int(8).push_opcode(OP_GREATERTHANOREQUAL).push_opcode(OP_ADD);
    let b = b.push_opcode(OP_OVER).push_int(12).push_opcode(OP_GREATERTHANOREQUAL).push_opcode(OP_ADD);
    b.push_opcode(OP_TUCK).push_opcode(OP_DUP).push_opcode(OP_ADD).push_opcode(OP_DUP).push_opcode(OP_ADD).push_opcode(OP_SUB)
}

/// `[.., n_190, n_191]` to `[.., d_380]`, the padding checked to be 0.
fn unpad(b: Builder) -> Builder {
    split(b.push_int(0).push_opcode(OP_NUMEQUALVERIFY)).push_int(0).push_opcode(OP_NUMEQUALVERIFY)
}

/// `assert`'s check: the signature, its padding canonical, its digits
/// dropped.
pub fn wots_assert_verify(b: Builder, pk: &WotsPublic) -> Builder {
    assert!(pk.params == wots_params(), "π1's key");
    (0..=NIBBLES).fold(unpad(b.wots_verify(pk)), |b, _| b.push_opcode(OP_DROP))
}

/// `challenge_assert`'s reveal under a Winternitz key: the copied signature
/// verified again (checksum included, as `assert` verified it, so a digit
/// hashed forward to select another key fails), the padding checked, the
/// digits parked on the altstack (`d_0` on top); then each 2-bit digit
/// selects the key whose signature follows in the witness.
pub fn wots_reveal_verify(b: Builder, pk: &WotsPublic, keys: &[[XOnlyPublicKey; VALUES]]) -> Builder {
    assert!(pk.params == wots_params() && keys.len() == DIGITS, "π1's key, a key set a digit");
    let b = (0..=NIBBLES).fold(unpad(b.wots_verify(pk)), |b, _| b.push_opcode(OP_TOALTSTACK));
    let b = (0..NIBBLES).fold(b, |b, n| {
        let b = split(b.push_opcode(OP_FROMALTSTACK)).push_opcode(OP_TOALTSTACK);
        let b = select(b, &keys[2 * n]).push_opcode(OP_CHECKSIGVERIFY);
        select(b.push_opcode(OP_FROMALTSTACK), &keys[2 * n + 1]).push_opcode(OP_CHECKSIGVERIFY)
    });
    select(b.push_opcode(OP_FROMALTSTACK), &keys[DIGITS - 1]).push_opcode(OP_CHECKSIGVERIFY)
}

/// The Winternitz reveal's witness elements, in consumption order: the
/// signature copied from `assert` (canonically encoded), then each digit's
/// completed signature.
pub fn reveal_args_wots(sig: &WotsSig, sigs: &[schnorr::Signature]) -> Vec<Vec<u8>> {
    sig.consumption_order().into_iter().chain(sigs.iter().map(|s| s.as_ref().to_vec())).collect()
}

/// [`extract`] for a Winternitz reveal: the signature (read as the script
/// did, [`read_wots`]) gives each digit's value, the completed signature
/// after it its secret.
pub fn extract_wots(pk: &WotsPublic, presigs: &[[AdaptorSig; VALUES]], args: &[Vec<u8>]) -> Option<(Vec<u8>, Vec<Secret>)> {
    let n = 2 * pk.params.total_digits() as usize;
    if presigs.len() != DIGITS || args.len() != n + DIGITS {
        return None;
    }
    let digits = wots_digits(&read_wots(pk, &args[..n])?);
    let secrets = digits.iter().zip(presigs).zip(&args[n..]).map(|((v, p), s)| secret_of(p, *v, s)).collect::<Option<Vec<_>>>()?;
    Some((digits, secrets))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_digit_is_read_as_the_script_reads_it() {
        // 15 and what the script clamps to it
        for item in [&[0x0f][..], &[0x10], &[0x7f], &[0x0f, 0x00], &[0xff, 0xff, 0xff, 0x7f], &[0x0f, 0x00, 0x00, 0x00]] {
            assert_eq!(script_digit(item), Some(15), "{item:?}");
        }
        // zero, however it is written: CScriptNum reads [0x80] (negative zero) as 0
        for item in [&[][..], &[0x00], &[0x80], &[0x00, 0x80], &[0, 0, 0, 0x80]] {
            assert_eq!(script_digit(item), Some(0), "{item:?}");
        }
        assert_eq!(script_digit(&[7]), Some(7));
        assert_eq!(script_digit(&[0x01, 0x00]), Some(1));
        // where the script fails: negative (OP_PICK of a negative index), or longer than a number (OP_MIN)
        for item in [&[0x8f][..], &[0x81], &[0x01, 0x80], &[0xff, 0xff, 0xff, 0xff], &[0x0f, 0, 0, 0, 0], &[0, 0, 0, 0, 0]] {
            assert_eq!(script_digit(item), None, "{item:?}");
        }
    }

    #[test]
    fn digits_pair_into_nibbles_and_back() {
        let digits: Vec<u8> = (0..DIGITS).map(|i| ((i * 7 + i / 3) % 4) as u8).collect();
        let msg = nibbles_to_msg(&digits);
        assert_eq!(msg.len(), WOTS_BYTES as usize);
        assert_eq!(msg[95] & 0x3f, 0, "six bits of padding");
        let key = WotsKey::new(&Seed::from_label("hub"));
        let sig = read_wots(&key.public(), &key.sign(&digits)).unwrap();
        assert_eq!(wots_digits(&sig), digits);
        assert_eq!(sig.message(), msg);
        // the extreme digits
        for v in [0, 3] {
            let all = vec![v; DIGITS];
            assert_eq!(wots_digits(&read_wots(&key.public(), &key.sign(&all)).unwrap()), all);
        }
    }

    #[test]
    fn a_signature_with_a_padding_bit_set_is_not_read() {
        let key = WotsKey::new(&Seed::from_label("hub"));
        let pk = key.public();
        let msg = nibbles_to_msg(&vec![3; DIGITS]);
        for flip in [0x01, 0x08, 0x10, 0x20] {
            let mut bad = msg.clone();
            bad[WOTS_BYTES as usize - 1] ^= flip;
            let sig = key.0.sign(&bad).expect("a message of the key's size");
            assert!(pk.verify(&sig).is_ok());
            assert!(read_wots(&pk, &sig.consumption_order()).is_none());
        }
    }

    #[test]
    fn a_signature_is_read_as_the_script_reads_it_and_no_other() {
        let key = WotsKey::new(&Seed::from_label("hub"));
        let pk = key.public();
        let digits: Vec<u8> = (0..DIGITS).map(|i| (i % 4) as u8).collect();
        let sig = key.sign(&digits);
        let canonical = read_wots(&pk, &sig).unwrap();
        assert_eq!(canonical.consumption_order(), sig, "a signature from the key is canonical");
        // every digit element re-encoded (15 as 0x10, others non-minimally, zero as negative zero)
        let reencoded: Vec<Vec<u8>> = sig
            .iter()
            .enumerate()
            .map(|(i, e)| match (i % 2, e.as_slice()) {
                (1, _) => e.clone(),
                (_, []) => vec![0x80],
                (_, [15]) => vec![0x10],
                (_, [v]) => vec![*v, 0],
                _ => unreachable!(),
            })
            .collect();
        assert_eq!(read_wots(&pk, &reencoded).unwrap(), canonical);
        // a digit the script fails on, or a forged one, isn't read
        let one = sig.iter().position(|e| e == &[1]).unwrap();
        assert!(one % 2 == 0);
        for bad in [vec![0x81], vec![1, 0, 0, 0, 0], vec![2]] {
            let mut s = sig.clone();
            s[one] = bad;
            assert!(read_wots(&pk, &s).is_none());
        }
        assert!(read_wots(&pk, &sig[2..]).is_none());
        assert!(read_wots(&WotsKey::new(&Seed::from_label("another")).public(), &sig).is_none());
    }
}
