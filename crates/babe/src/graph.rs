//! A contract's dispute graph: the L2's front, then BABE's tail with the
//! roles swapped (the hub proves).
//!
//! ```text
//! contract output (key path: the fold; leaves: default, and the front's
//! │                first link)
//! └─ front links (the L2's: request, and whatever its exit adds), each
//!     │          output with its terminal (a timeout paying the user,
//!     │          a correction's payout, ...)
//!     └─ assert (the hub: π1 under its one-time key; π2 and π3 it hands
//!         │      over off chain)
//!         ├─ success (after Δ2)            → the front's choice
//!         └─ challenge_assert (the user: the reveal)
//!             ├─ wrongly_challenged_k      → the front's choice, the hub by
//!             │                              default (its proof was valid)
//!             └─ failure (after Δ1)        → the user: her claim
//! ```
//!
//! `success` and `failure` are the prover's, as in BABE, and the prover is
//! the hub. The user garbled the kept instances (`hmsg` their hashlocks),
//! so she holds the input secrets and reveals π1's in her challenge, by
//! completing the hub's adaptor pre-signatures; the hub evaluates them and
//! answers with a `msg`. The hub keeps its signature on
//! `wrongly_challenged` from her ([`Graph::withheld`]): she knows every
//! `msg` and could post it herself, large and at a low fee rate, and pin
//! the hub's own (papers/lichen-babe §7). It is TRUC (version 3), which
//! bounds what could pin with it.
//!
//! Every transaction has one input: the value flows through one chain from
//! the contract output, and each output of the chain has its terminal (a
//! terminal can't pay into a pre-signed transaction: its broadcaster adds
//! a fee input, which changes its id).
//!
//! An L2 describes its front with [`Front`]: its links (each spends the
//! output before it by a leaf of the L2's, and its own output has a
//! terminal), who gets what on each terminal, and what `success` pays.

use anyhow::{ensure, Context, Result};
use lichen_btc::bitcoin::opcodes::all::*;
use lichen_btc::bitcoin::script::Builder;
use lichen_btc::bitcoin::transaction::Version;
use lichen_btc::bitcoin::{Amount, OutPoint, Transaction, TxOut, Txid};
use lichen_btc::script::BuilderExt;
use lichen_btc::secp256k1::{Message, XOnlyPublicKey};
use lichen_btc::sighash::tapscript_sighash;
use lichen_btc::taptree::{Leaf, TapTree};
use lichen_btc::tx::Timelock;
use lichen_contract::{Core, ContractCtx, Presign, Role, POST_CSV};
use lichen_wots::{Chain, WotsExt, WotsPublic, WotsPublicOf};

use crate::reveal::{read_wots, wots_digits, wots_params, wots_reveal_verify, LamportPub, Preimage};
use crate::setup::{Hash, DIGITS, VALUES};

/// BABE's tail windows, relative, in blocks: `Δ2` for her challenge, `Δ1`
/// for the hub's answer.
#[derive(Clone, Copy, Debug, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
pub struct Windows {
    pub delta2: u16,
    pub delta1: u16,
}

/// How the hub signs π1's 254 two-bit digits in `assert`. A graph made
/// before this choice existed is `Lamport`.
#[derive(Clone, Debug, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
pub enum Pi1 {
    /// A one-time Lamport key (a preimage a digit). `pair`: whether
    /// `assert` carries π2 and π3 beside π1, its leaf dropping them unread,
    /// as graphs made before they went off chain do (an L2 keeping those).
    Lamport { key: LamportPub, pair: bool },
    /// A Winternitz key ([`crate::reveal::WotsKey`]) on the digits paired
    /// into nibbles, its checksum verified in script. π2 and π3 are never
    /// on chain with it.
    Wots(#[serde(with = "crate::hexbytes::wots")] WotsPublic),
}

impl Pi1 {
    /// π1's digits from `assert`'s arguments (consumption order, below
    /// both signatures), as its leaf reads them: None where the leaf would
    /// fail. A Winternitz signature is read as the script does
    /// ([`crate::reveal::script_digit`]), so a re-encoded digit reads the
    /// same.
    pub fn read(&self, args: &[Vec<u8>]) -> Option<Vec<u8>> {
        match self {
            Pi1::Lamport { key, pair } => {
                let (signed, p) = Graph::read_assert(args)?;
                if p.is_some() != *pair {
                    return None;
                }
                signed.iter().enumerate().map(|(d, a)| key.read(d, a)).collect()
            }
            Pi1::Wots(pk) => Some(wots_digits(&read_wots(pk, args)?)),
        }
    }
}

/// What BABE's tail is built from: how the hub signs π1 and its one-time
/// adaptor keys, a digit and value; the kept instances' hashlocks,
/// `SHA-256(msg)`; the windows.
#[derive(Clone, Debug)]
pub struct Tail {
    pub pi1: Pi1,
    pub adaptor: Vec<[XOnlyPublicKey; VALUES]>,
    pub hmsg: Vec<Hash>,
    pub windows: Windows,
}

/// Who a terminal pays: the user's claim (her bit outputs read her
/// signature on `b`), everything to the hub, or another payout of the
/// front's, by name ([`Front::pay`]).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Payout {
    User,
    Hub,
    Other(&'static str),
}

/// A front link: its name and poster, the leaf (of the output before it)
/// it spends, a witness of its shape (each element's size, for its floor),
/// its fixed outputs after its anchor (`extra`: an L2's publication
/// slots, say; none of them dust, they come out of the value the chain
/// carries, [`Core::link_extra`]), and its own output's terminal: its
/// name, its window (relative) and what it pays.
pub struct FrontLink {
    pub name: &'static str,
    pub poster: Role,
    pub leaf: Leaf,
    pub shape: Vec<Vec<u8>>,
    pub extra: Vec<TxOut>,
    pub terminal: &'static str,
    pub window: u16,
    pub pays: Payout,
}

/// An L2's front: the links from the contract output to `assert`.
pub trait Front: Send + Sync {
    /// The contract's terms, parameters and both parties' keys.
    fn core(&self) -> Core<'_>;
    /// The links, the first spending the contract output (its leaf is the
    /// contract output's dispute leaf), the last's output what `assert`
    /// spends. Each leaf's name is its link's.
    fn links(&self) -> Result<Vec<FrontLink>>;
    /// A payout of the front's: the outputs of a terminal paying `which`
    /// from `available`. [`Payout::User`] and [`Payout::Hub`] included.
    fn pay(&self, which: Payout, available: Amount) -> Result<Vec<TxOut>>;
    /// What `success` pays (an assertion unchallenged).
    fn success(&self) -> Payout;
    /// What `wrongly_challenged_k` pays (the user challenged a valid
    /// proof): everything to the hub, by default, the cost of a challenge
    /// she could have known was wrong by checking the proof first.
    ///
    /// This only chooses the transactions. The stock wallet and hub
    /// assume the default: the wallet records the contract as lost and the
    /// hub closes it without collecting. A front that returns another
    /// payout must collect it itself (sweep its outputs of
    /// `wrongly_challenged_k`), or they stay unspent without an error.
    fn wrongly_challenged(&self) -> Payout {
        Payout::Hub
    }
}

/// `name`'s leaf: `b`, then `OP_1`.
pub fn ok_leaf(name: &str, b: Builder, timelock: Timelock) -> Leaf {
    Leaf::new(name, b.push_int(1).into_script(), timelock)
}

/// `Builder` with a relative lock, and the lock.
pub fn after(blocks: u16) -> (Builder, Timelock) {
    (Builder::new().csv(blocks), Timelock::csv(blocks))
}

/// Drop `n` stack items.
pub fn drop_n(b: Builder, n: usize) -> Builder {
    let b = (0..n / 2).fold(b, |b, _| b.push_opcode(OP_2DROP));
    if n % 2 == 1 {
        b.push_opcode(OP_DROP)
    } else {
        b
    }
}

/// Verify a one-time signature and drop its message digits.
pub fn verify_drop<H: Chain>(b: Builder, key: &WotsPublicOf<H>) -> Builder {
    drop_n(b.wots_verify(key), key.params.message_digits as usize)
}

/// The 2-of-2 every pre-signed path carries, after `b` (a lock).
pub fn signed(ctx: &ContractCtx, (b, tl): (Builder, Timelock)) -> (Builder, Timelock) {
    (ctx.two_of_two_verify(b), tl)
}

/// A front link's leaf, posted a block after the output before it (or,
/// for the first, `to_self_delay` after the funding): the 2-of-2, then
/// `script` on the link's own arguments.
pub fn link_leaf(ctx: &ContractCtx, name: &str, first: bool, script: impl FnOnce(Builder) -> Builder) -> Leaf {
    let lock = if first {
        let d = ctx.params.to_self_delay;
        if d > 0 {
            after(d)
        } else {
            (Builder::new(), Timelock::NONE)
        }
    } else {
        after(POST_CSV)
    };
    let (b, tl) = signed(ctx, lock);
    ok_leaf(name, script(b), tl)
}

/// A terminal's leaf, after `window`: the 2-of-2 alone.
fn terminal_leaf(ctx: &ContractCtx, name: &str, window: u16) -> Leaf {
    let (b, tl) = signed(ctx, after(window));
    ok_leaf(name, b, tl)
}

/// A contract's graph: the L2's front, then the tail.
pub struct Graph {
    pub front: Box<dyn Front>,
    pub tail: Tail,
}

impl Graph {
    pub fn new(front: Box<dyn Front>, tail: Tail) -> Result<Graph> {
        let signs_pi1 = match &tail.pi1 {
            Pi1::Lamport { key, .. } => key.0.len() == DIGITS,
            Pi1::Wots(pk) => pk.params == wots_params() && pk.digits.len() == pk.params.total_digits() as usize,
        };
        ensure!(signs_pi1 && tail.adaptor.len() == DIGITS, "a π1 key covering its digits, and an adaptor key set per digit");
        ensure!(!tail.hmsg.is_empty(), "a kept instance at least");
        ensure!(tail.windows.delta1 > POST_CSV && tail.windows.delta2 > POST_CSV, "each window longer than a post's lock");
        let g = Graph { front, tail };
        let links = g.front.links()?;
        ensure!(!links.is_empty(), "a front of one link at least");
        for l in &links {
            ensure!(l.leaf.name == l.name && l.window > POST_CSV, "{}: its leaf named as the link, its terminal's window longer than a post's lock", l.name);
        }
        Ok(g)
    }
    pub fn core(&self) -> Core<'_> {
        self.front.core()
    }
    fn ctx(&self) -> ContractCtx<'_> {
        self.core().ctx()
    }
    pub fn value(&self) -> Amount {
        self.core().value()
    }

    /// The contract output's tree: the parties' MuSig2 key (the fold), the
    /// default, and the front's first link.
    pub fn tree(&self) -> Result<TapTree> {
        let first = self.front.links()?.remove(0);
        self.core().tree(first.leaf)
    }
    /// `assert`'s leaf: π1's digits under the hub's key ([`Pi1`]), and
    /// nothing else. π2 and π3 the hub hands the user off chain: unsigned
    /// beside π1, whoever relayed or mined `assert` could replace them, its
    /// txid the same, and so have her challenge a true assertion; nor does
    /// the chain have to carry what a hub withholding them could as well
    /// post false. She challenges an assertion she has no valid proof of.
    /// With [`Pi1::Lamport`]'s `pair`, π2 and π3 beside π1, dropped unread.
    /// A Winternitz signature is verified with its checksum, and its message
    /// digits dropped.
    fn assert_leaf(&self) -> Leaf {
        let (b, tl) = signed(&self.ctx(), after(POST_CSV));
        let b = match &self.tail.pi1 {
            Pi1::Lamport { key, pair } => {
                let b = key.verify(b);
                if *pair {
                    b.push_opcode(OP_2DROP)
                } else {
                    b
                }
            }
            Pi1::Wots(pk) => verify_drop(b, pk),
        };
        ok_leaf("assert", b, tl)
    }
    /// `assert`'s output: the user's `challenge_assert`, the reveal; or,
    /// after `Δ2`, `success`.
    pub fn asserted(&self) -> Result<TapTree> {
        let (b, tl) = signed(&self.ctx(), after(POST_CSV));
        let b = match &self.tail.pi1 {
            Pi1::Lamport { key, .. } => crate::reveal::reveal_verify(b, key, &self.tail.adaptor),
            Pi1::Wots(pk) => wots_reveal_verify(b, pk, &self.tail.adaptor),
        };
        TapTree::new(vec![ok_leaf("challenge_assert", b, tl), terminal_leaf(&self.ctx(), "success", self.tail.windows.delta2)])
    }
    /// `challenge_assert`'s output: the hub's `wrongly_challenged_k`, a
    /// kept instance's `msg`; or, after `Δ1`, `failure`, hers.
    pub fn challenged(&self) -> Result<TapTree> {
        let mut leaves: Vec<Leaf> = self
            .tail
            .hmsg
            .iter()
            .enumerate()
            .map(|(k, h)| {
                let (b, tl) = signed(&self.ctx(), after(POST_CSV));
                ok_leaf(&format!("wrongly_challenged_{k}"), b.push_opcode(OP_SHA256).push_bytes(h).push_opcode(OP_EQUALVERIFY), tl)
            })
            .collect();
        leaves.push(terminal_leaf(&self.ctx(), "failure", self.tail.windows.delta1));
        TapTree::new(leaves)
    }

    /// Every link of the chain: the front's, then `assert` and
    /// `challenge_assert`, each with the tree of the output it makes and
    /// that output's terminal.
    #[allow(clippy::type_complexity)]
    fn chain(&self) -> Result<Vec<(String, Role, Vec<Vec<u8>>, Vec<TxOut>, TapTree, String, Payout)>> {
        let links = self.front.links()?;
        let ctx = self.ctx();
        let mut out = vec![];
        for (k, l) in links.iter().enumerate() {
            let next = match links.get(k + 1) {
                Some(n) => n.leaf.clone(),
                None => self.assert_leaf(),
            };
            let tree = TapTree::new(vec![next, terminal_leaf(&ctx, l.terminal, l.window)])?;
            out.push((l.name.to_string(), l.poster, l.shape.clone(), l.extra.clone(), tree, l.terminal.to_string(), l.pays));
        }
        // A Winternitz signature's digit element is 0 or 1 byte; the shape
        // takes 1 (a maximal honest signature, no digit 0), so a floor is
        // never short. Re-encoded digits (up to 4 bytes) are the poster's
        // to pay for.
        let wots_sig = |pk: &WotsPublic| -> Vec<Vec<u8>> { (0..pk.params.total_digits()).flat_map(|_| [vec![0u8; 1], vec![0u8; 20]]).collect() };
        let assert_shape = match &self.tail.pi1 {
            Pi1::Lamport { pair, .. } => {
                let pair = if *pair { vec![vec![0u8; 64], vec![0u8; 32]] } else { vec![] };
                vec![vec![0u8; 20]; DIGITS].into_iter().chain(pair).collect()
            }
            Pi1::Wots(pk) => wots_sig(pk),
        };
        out.push(("assert".into(), Role::Hub, assert_shape, vec![], self.asserted()?, "success".into(), self.front.success()));
        let reveal = (0..DIGITS).map(|_| vec![0u8; 64]);
        let challenge_shape = match &self.tail.pi1 {
            Pi1::Lamport { .. } => (0..DIGITS).flat_map(|_| [vec![0u8; 20], vec![0u8; 64]]).collect(),
            Pi1::Wots(pk) => wots_sig(pk).into_iter().chain(reveal).collect(),
        };
        out.push(("challenge_assert".into(), Role::User, challenge_shape, vec![], self.challenged()?, "failure".into(), Payout::User));
        Ok(out)
    }

    /// The links' names in order, the front's then the tail's.
    pub fn link_names(&self) -> Result<Vec<String>> {
        Ok(self.chain()?.into_iter().map(|c| c.0).collect())
    }
    /// The front's links' names in order.
    pub fn front_names(&self) -> Result<Vec<&'static str>> {
        Ok(self.front.links()?.iter().map(|l| l.name).collect())
    }
    /// Who posts link `name`.
    pub fn poster(&self, name: &str) -> Result<Role> {
        self.chain()?.into_iter().find(|c| c.0 == name).map(|c| c.1).with_context(|| format!("no link {name}"))
    }
    /// The terminal on link `name`'s output.
    pub fn terminal_of(&self, name: &str) -> Result<String> {
        self.chain()?.into_iter().find(|c| c.0 == name).map(|c| c.5).with_context(|| format!("no link {name}"))
    }

    /// Every transaction the parties pre-sign, the contract output at
    /// `funding`: the default; the chain and each output's terminal; per
    /// kept instance, `wrongly_challenged_k`, paying the front's
    /// [`Front::wrongly_challenged`].
    pub fn presign(&self, funding: OutPoint) -> Result<Vec<Presign>> {
        let tree = self.tree()?;
        let c_out = TxOut { value: self.value(), script_pubkey: tree.script_pubkey() };
        let mut out = vec![self.core().default_tx(&tree, funding)?];
        let (mut prev, mut op, mut prev_out) = (tree, funding, c_out);
        for (name, poster, shape, extra, next, terminal, pays) in self.chain()? {
            let link = self.core().link_extra(&name, poster, shape, &prev, &name, op, &prev_out, next.script_pubkey(), extra)?;
            let n_out = link.tx.output[0].clone();
            op = OutPoint { txid: link.tx.compute_txid(), vout: 0 };
            out.push(link);
            out.push(Presign::new(&terminal, &next, &terminal, op, &n_out, self.front.pay(pays, n_out.value)?, false)?);
            (prev, prev_out) = (next, n_out);
        }
        for k in 0..self.tail.hmsg.len() {
            let name = format!("wrongly_challenged_{k}");
            let pays = match self.front.wrongly_challenged() {
                Payout::Hub => self.core().pay_hub(prev_out.value),
                which => self.front.pay(which, prev_out.value)?,
            };
            let mut w = Presign::new(&name, &prev, &name, op, &prev_out, pays, false)?;
            w.tx.version = Version::non_standard(3);
            out.push(w);
        }
        Ok(out)
    }

    /// Whether the hub keeps its signature on `name` from the user.
    pub fn withheld(name: &str) -> bool {
        name.starts_with("wrongly_challenged_")
    }

    /// Link `name`'s sighash in `set` (its one input, by its leaf, the
    /// default sighash): `challenge_assert`'s is what the hub's adaptor
    /// pre-signatures sign.
    pub fn link_sighash(set: &[Presign], name: &str) -> Result<Message> {
        let p = set.iter().find(|p| p.name == name).with_context(|| format!("no {name}"))?;
        tapscript_sighash(&p.tx, 0, std::slice::from_ref(&p.prevout), &p.leaf)
    }

    // ----- the tail's witnesses, below both signatures -----

    /// `assert`'s: π1's digits, Lamport-signed.
    pub fn assert_wire(preimages: &[Preimage]) -> Vec<Vec<u8>> {
        preimages.iter().rev().map(|p| p.to_vec()).collect()
    }
    /// `assert`'s with [`Pi1::Lamport`]'s `pair`: π1's digits, then π2 and π3.
    pub fn assert_wire_with_pair(preimages: &[Preimage], pi2: &[u8], pi3: &[u8]) -> Vec<Vec<u8>> {
        [pi3.to_vec(), pi2.to_vec()].into_iter().chain(Self::assert_wire(preimages)).collect()
    }
    /// `assert`'s under [`Pi1::Wots`]: π1's signature
    /// ([`crate::reveal::WotsKey::sign`], consumption order).
    pub fn assert_wire_wots(sig: &[Vec<u8>]) -> Vec<Vec<u8>> {
        sig.iter().rev().cloned().collect()
    }
    /// Read a Lamport `assert`'s arguments (consumption order, below both
    /// signatures): π1's preimages, then π2 and π3 if it carries them
    /// ([`Pi1::Lamport`]'s `pair`; its leaf fixes which). For π1's digits
    /// under either key, [`Pi1::read`].
    pub fn read_assert(args: &[Vec<u8>]) -> Option<(&[Vec<u8>], Option<(&[u8], &[u8])>)> {
        match args.len() {
            n if n == DIGITS => Some((args, None)),
            n if n == DIGITS + 2 => Some((&args[..DIGITS], Some((&args[DIGITS][..], &args[DIGITS + 1][..])))),
            _ => None,
        }
    }
    /// `challenge_assert`'s: the reveal ([`crate::reveal::reveal_args`], or
    /// [`crate::reveal::reveal_args_wots`] under [`Pi1::Wots`]).
    pub fn challenge_wire(args: Vec<Vec<u8>>) -> Vec<Vec<u8>> {
        args.into_iter().rev().collect()
    }
    /// `wrongly_challenged`'s: `msg`.
    pub fn wrongly_wire(msg: &[u8; 32]) -> Vec<Vec<u8>> {
        vec![msg.to_vec()]
    }
}

/// A link's arguments (consumption order), below both 2-of-2 signatures.
pub fn link_args(tx: &Transaction) -> Vec<Vec<u8>> {
    lichen_btc::witness::witness_args_consumption_order(&tx.input[0].witness).into_iter().skip(2).collect()
}

/// A link's txid in a pre-signed set.
pub fn txid_in(set: &[Presign], name: &str) -> Result<Txid> {
    Ok(set.iter().find(|p| p.name == name).with_context(|| format!("no {name}"))?.tx.compute_txid())
}

#[cfg(test)]
mod tests {
    use super::*;

    /// `assert`'s arguments as `read_assert` takes them: its wire, last
    /// pushed first.
    fn args(wire: Vec<Vec<u8>>) -> Vec<Vec<u8>> {
        wire.into_iter().rev().collect()
    }

    fn preimages() -> Vec<Preimage> {
        (0..DIGITS).map(|i| [i as u8; 20]).collect()
    }

    #[test]
    fn assert_carries_pi1s_preimages_alone() {
        let args = args(Graph::assert_wire(&preimages()));
        assert_eq!(args.len(), DIGITS);
        let (read, pair) = Graph::read_assert(&args).unwrap();
        assert_eq!(read, preimages().iter().map(|p| p.to_vec()).collect::<Vec<_>>());
        assert_eq!(pair, None);
        assert!(Graph::read_assert(&args[1..]).is_none());
    }

    #[test]
    fn an_assert_with_its_pair_carries_pi2_and_pi3_beside_pi1() {
        let args = args(Graph::assert_wire_with_pair(&preimages(), &[2; 64], &[3; 32]));
        let (read, pair) = Graph::read_assert(&args).unwrap();
        assert_eq!(read, preimages().iter().map(|p| p.to_vec()).collect::<Vec<_>>());
        assert_eq!(pair, Some((&[2u8; 64][..], &[3u8; 32][..])));
    }

    fn keys() -> (crate::reveal::LamportKey, crate::reveal::WotsKey) {
        let seed = lichen_btc::keys::Seed::from_label("hub");
        (crate::reveal::LamportKey::new(&seed, DIGITS), crate::reveal::WotsKey::new(&seed))
    }

    #[test]
    fn pi1_reads_its_digits_under_either_key() {
        let (lamport, wots) = keys();
        let digits: Vec<u8> = (0..DIGITS).map(|i| (i % 4) as u8).collect();
        let plain = args(Graph::assert_wire(&lamport.sign(&digits)));
        let key = lamport.public();
        assert_eq!(Pi1::Lamport { key: key.clone(), pair: false }.read(&plain), Some(digits.clone()));
        assert_eq!(Pi1::Lamport { key: key.clone(), pair: true }.read(&plain), None, "its leaf fixes whether π2 and π3 are there");
        let paired = args_of_pair(&lamport.sign(&digits));
        assert_eq!(Pi1::Lamport { key, pair: true }.read(&paired), Some(digits.clone()));
        let sig = wots.sign(&digits);
        assert_eq!(args(Graph::assert_wire_wots(&sig)), sig);
        assert_eq!(Pi1::Wots(wots.public()).read(&sig), Some(digits));
        assert_eq!(Pi1::Wots(wots.public()).read(&plain), None);
    }

    fn args_of_pair(preimages: &[Preimage]) -> Vec<Vec<u8>> {
        args(Graph::assert_wire_with_pair(preimages, &[2; 64], &[3; 32]))
    }

    #[test]
    fn pi1_round_trips_as_text_and_an_old_graph_is_lamport() {
        let (lamport, wots) = keys();
        for pi1 in [Pi1::Lamport { key: lamport.public(), pair: false }, Pi1::Wots(wots.public())] {
            let text = serde_json::to_string(&pi1).unwrap();
            assert_eq!(serde_json::from_str::<Pi1>(&text).unwrap(), pi1);
        }
        assert!(serde_json::to_string(&Pi1::Wots(wots.public())).unwrap().starts_with(r#"{"Wots":{"params":{"message_digits":128,"checksum_digits":3},"digits":["#));
    }
}
