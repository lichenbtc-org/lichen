//! The transactions a contract's graph is signed over, pinned: for fixed
//! keys and terms, the txid of every transaction `Graph::presign` returns,
//! the contract output's script, and the cooperative closes. A change that
//! builds another transaction for terms an existing contract may hold
//! breaks this test; one that adds a variant keeps it and pins its own.
//!
//! The front plays both payouts the contract crate builds: the user's
//! claim (`Core::pay_alice`) and a value the hub signed
//! (`Core::pay_reduced`), so the bit outputs' and the reserves' scripts are
//! in the txids.
//!
//! On a mismatch the test prints the whole table as it now is.

use lichen_babe::graph::{link_leaf, Front, FrontLink, Graph, Payout, Pi1, Tail, Windows};
use lichen_babe::reveal::{AdaptorKeys, LamportKey, WotsKey};
use lichen_babe::setup::DIGITS;
use lichen_btc::bitcoin::{Amount, OutPoint, ScriptBuf, TxOut, Txid};
use lichen_btc::keys::Seed;
use lichen_contract::{ContractParams, Core, PartyKeys, PartyPubKeys, Role, Terms};
use lichen_wots::{WotsParams, WotsPublic, WotsSecret};

const REDUCED: Payout = Payout::Other("reduced");

/// Two links, the user's `request` and the hub's `respond`: `request`
/// times out to her claim, `respond` to what the hub signed, and so does
/// `success`.
struct TwoLinks {
    terms: Terms,
    params: ContractParams,
    pubs: [PartyPubKeys; 2],
    b_key: WotsPublic,
    hub_b: WotsPublic,
    /// Where the default returns her reserve: her payout script, as before
    /// `Core::close_spk` existed, so the transactions are the same.
    close: ScriptBuf,
}

impl Front for TwoLinks {
    fn core(&self) -> Core<'_> {
        Core { terms: &self.terms, params: &self.params, pubs: &self.pubs, close_spk: &self.close }
    }
    fn links(&self) -> anyhow::Result<Vec<FrontLink>> {
        let ctx = self.core().ctx();
        Ok(vec![
            FrontLink {
                name: "request",
                poster: Role::User,
                leaf: link_leaf(&ctx, "request", true, |b| b),
                shape: vec![vec![0; 20]; 4],
                extra: vec![],
                terminal: "request_timeout",
                window: 3,
                pays: Payout::User,
            },
            FrontLink {
                name: "respond",
                poster: Role::Hub,
                leaf: link_leaf(&ctx, "respond", false, |b| b),
                shape: vec![vec![0; 64]],
                extra: vec![],
                terminal: "respond_timeout",
                window: 3,
                pays: REDUCED,
            },
        ])
    }
    fn pay(&self, which: Payout, available: Amount) -> anyhow::Result<Vec<TxOut>> {
        match which {
            Payout::User => self.core().pay_alice(&self.b_key, available),
            Payout::Hub => Ok(self.core().pay_hub(available)),
            REDUCED => self.core().pay_reduced(&self.hub_b, available),
            Payout::Other(other) => anyhow::bail!("no payout {other}"),
        }
    }
    fn success(&self) -> Payout {
        REDUCED
    }
}

fn graph_with(terms: Terms, pi1: Pi1) -> Graph {
    let alice = PartyKeys::from_seed(Role::User, Seed::from_label("alice"));
    let hub = PartyKeys::from_seed(Role::Hub, Seed::from_label("hub"));
    let front = TwoLinks {
        terms,
        params: ContractParams::regtest(Amount::ZERO),
        pubs: [alice.public(), hub.public()],
        b_key: WotsSecret::from_entropy(WotsParams::for_bytes(4), [6; 32]).public(),
        hub_b: WotsSecret::from_entropy(WotsParams::for_bytes(4), [5; 32]).public(),
        close: alice.public().payout_spk,
    };
    let seed = Seed::from_label("hub/prover");
    let tail = Tail { pi1, adaptor: AdaptorKeys::new(&seed, DIGITS).public(), hmsg: vec![[1; 32], [2; 32]], windows: Windows { delta2: 3, delta1: 3 } };
    Graph::new(Box::new(front), tail).unwrap()
}

fn graph(terms: Terms) -> Graph {
    let seed = Seed::from_label("hub/prover");
    graph_with(terms, Pi1::Lamport(LamportKey::new(&seed, DIGITS).public()))
}

/// Bits from 0, no rest; and from bit 2 with a rest, the contract of any
/// size.
fn terms(rest: u32) -> Terms {
    let low_bits = if rest == 0 { 0 } else { 2 };
    Terms { id: 1, unit: Amount::from_sat(1_000), bits: 10, low_bits, deposit: 400, t_close: 100_000, reserve_alice: Amount::from_sat(20_000), reserve_hub: Amount::from_sat(100_000), rest, no_equiv: false }
}

/// [`terms`] with payouts that carry no `equiv_b`.
fn terms_no_equiv(rest: u32) -> Terms {
    Terms { no_equiv: true, ..terms(rest) }
}

/// Each pinned name and its value (a txid, or the contract's script).
fn table(g: &Graph) -> Vec<(String, String)> {
    let funding = OutPoint { txid: Txid::from_raw_hash(lichen_btc::bitcoin::hashes::Hash::all_zeros()), vout: 0 };
    let tree = g.tree().unwrap();
    let mut rows = vec![("contract".to_string(), tree.script_pubkey().to_hex_string())];
    rows.extend(g.presign(funding).unwrap().into_iter().map(|p| (p.name, p.tx.compute_txid().to_string())));
    for units in [0, 3] {
        let fold = g.core().fold(&tree, funding, g.core().terms.unit * units, Amount::from_sat(500)).unwrap();
        rows.push((format!("fold_{units}"), fold.tx.compute_txid().to_string()));
    }
    rows
}

fn check(g: &Graph, pinned: &[(&str, &str)]) {
    let rows = table(g);
    let got: Vec<(&str, &str)> = rows.iter().map(|(n, v)| (n.as_str(), v.as_str())).collect();
    if got != pinned {
        let lines: Vec<String> = got.iter().map(|(n, v)| format!("        (\"{n}\", \"{v}\"),")).collect();
        panic!("the graph's transactions changed; now:\n{}", lines.join("\n"));
    }
}

#[test]
fn the_graph_of_a_contract_without_a_rest_is_unchanged() {
    check(
        &graph(terms(0)),
        &[
            ("contract", "5120317dc1f0df8b878245a1eccd0ec68d61d9d3d5b2862c94c1807b659f027696c2"),
            ("default", "31d31d7e09fa7b4f1d54c26fcb1232445c99e67fb0ce9bbf0e6b75a74a45e91e"),
            ("request", "402a77a0a23e9a20aa6bfa3519dd8624c4567049f63fcf45f71b5b2696241c85"),
            ("request_timeout", "32b80cc82f58c0c451afd10fb839f8263ce06c8095875d868137fc96b1ed84cd"),
            ("respond", "1fe1586a6823c40c12ea0625bf4e31fdfe81dd8827f395bfb00fa7df590261f1"),
            ("respond_timeout", "ed5cb369153923fa042c1c98666713b288d15e9a5f9b0d3a52b9e19b024aa13c"),
            ("assert", "a24b296b98f2ab21f97156c5c523d3f6c82d73a84ff7052e64764b39cb0c3f44"),
            ("success", "6b7df1bdf7e6d9a19527cde1dd9e1b1110e04d7297599949a63430f9245f80ad"),
            ("challenge_assert", "2b769d8bce8724f5ccd698d026499f29d16a92a49732ef75a7e0042da5e19815"),
            ("failure", "73c4fbe93224fda96dcdaf6bcea5433d45c29b2787205c1734736316ebb3952f"),
            ("wrongly_challenged_0", "848baec625ac012ed938e272f7e64393321a9d74de6a3817b8bf5375f5282d5f"),
            ("wrongly_challenged_1", "848baec625ac012ed938e272f7e64393321a9d74de6a3817b8bf5375f5282d5f"),
            ("fold_0", "7b2875b1f1c8bab238ba34e23160978b16fa59f5fb09a6e9b67cb744ab0c3dd3"),
            ("fold_3", "a4746459538ab0ac7cf83d025303a95384d3e9d65666249072872f4c510de601"),
        ],
    );
}

#[test]
fn the_graph_of_a_contract_with_a_rest_is_unchanged() {
    check(
        &graph(terms(7)),
        &[
            ("contract", "5120317dc1f0df8b878245a1eccd0ec68d61d9d3d5b2862c94c1807b659f027696c2"),
            ("default", "7a1e1cb6bb428b594c75397c12b1a777a22943fd8dac19ecb0343d74f7c3f4c0"),
            ("request", "f3282293114ccfa169929c1eb982d27309ed45c9f59c4c9e0c12fcaf621486e9"),
            ("request_timeout", "fd6ff7bedc1f644c44f7aff812a556eb26883e2bb9ec27b37cb7b3825249f603"),
            ("respond", "12eb8410c2d10f5aa335d86e1e5f18631bcd5084119982ee2a814911aa143d04"),
            ("respond_timeout", "a521541922d60762ab2ca2030ebfaca9495c9568e6bb1d2501d2c6b6d4ab0dbf"),
            ("assert", "146d937909fbea2926fb6f04dd19d74a55992da0079501a2c572ca0955db00b6"),
            ("success", "20e3be8bb05d0314df47db21d94904a3d29ea20f11be20fbe4300661ee280aef"),
            ("challenge_assert", "eb1a4d1ec085f2d83425c6113fb4a327d6c5c2f97cdf15981bf5d3295e37d024"),
            ("failure", "cb5b8423de32ff44af505e0aeb7c283c1773578b4e9b67d35a073751d5d62109"),
            ("wrongly_challenged_0", "0396f20be2bc842992b7128e9c0ca1eeb7bfb7ab987296d4c8d3051d543d5ec4"),
            ("wrongly_challenged_1", "0396f20be2bc842992b7128e9c0ca1eeb7bfb7ab987296d4c8d3051d543d5ec4"),
            ("fold_0", "dbef0a1344018295b52f5b38ff8e4c24d2795fd967abf3ce7c9b3af874ab253b"),
            ("fold_3", "3c01772045ebee31195435c43cdabd12cfd89f240ff3f8f8b9775bdd5a8892fb"),
        ],
    );
}

/// With no reserve of hers, no output of the graph is below dust (the
/// anchors are exactly 330), the default pays the hub alone, and so does a
/// fold of nothing.
#[test]
fn a_contract_without_a_user_reserve_has_no_dust_output() {
    for rest in [0, 7] {
        let mut t = terms(rest);
        t.reserve_alice = Amount::ZERO;
        let g = graph(t);
        let core = g.core();
        let hub_spk = core.pubs[1].payout_spk.clone();
        let funding = OutPoint { txid: Txid::from_raw_hash(lichen_btc::bitcoin::hashes::Hash::all_zeros()), vout: 0 };
        let tree = g.tree().unwrap();
        let presigned = g.presign(funding).unwrap();
        for p in &presigned {
            for o in &p.tx.output {
                assert!(o.value >= core.params.dust, "{}: an output of {} (rest {rest})", p.name, o.value);
            }
        }
        let default = presigned.iter().find(|p| p.name == "default").unwrap();
        assert_eq!(default.tx.output.len(), 1, "rest {rest}");
        assert_eq!(default.tx.output[0].script_pubkey, hub_spk);
        for units in [0, 3] {
            let fold = core.fold(&tree, funding, core.terms.unit * units, Amount::from_sat(500)).unwrap();
            assert!(fold.tx.output.iter().all(|o| o.value >= core.params.dust), "fold_{units} (rest {rest})");
            if units == 0 {
                assert_eq!(fold.tx.output.len(), 1);
                assert_eq!(fold.tx.output[0].script_pubkey, hub_spk);
            } else {
                assert_eq!(fold.tx.output.len(), 2);
                assert_eq!(fold.tx.output[0].value, core.terms.unit * 3);
            }
        }
    }
}

#[test]
fn the_graph_of_a_contract_without_a_rest_and_no_equiv_is_pinned() {
    check(
        &graph(terms_no_equiv(0)),
        &[
            ("contract", "5120317dc1f0df8b878245a1eccd0ec68d61d9d3d5b2862c94c1807b659f027696c2"),
            ("default", "31d31d7e09fa7b4f1d54c26fcb1232445c99e67fb0ce9bbf0e6b75a74a45e91e"),
            ("request", "402a77a0a23e9a20aa6bfa3519dd8624c4567049f63fcf45f71b5b2696241c85"),
            ("request_timeout", "fa4121cf23f4f56e0f31903b3f361158fc3a15b4b4a41d137d87aff6cb04bd62"),
            ("respond", "1fe1586a6823c40c12ea0625bf4e31fdfe81dd8827f395bfb00fa7df590261f1"),
            ("respond_timeout", "7180ba214068b9c6c2446258e27ba82ad1dc3e9a0f4f6a58b9da80eb4a27de71"),
            ("assert", "a24b296b98f2ab21f97156c5c523d3f6c82d73a84ff7052e64764b39cb0c3f44"),
            ("success", "085e63df81d91dee379e71723e423cf9f5be3ca346273f6129c8ac8c33057b4f"),
            ("challenge_assert", "2b769d8bce8724f5ccd698d026499f29d16a92a49732ef75a7e0042da5e19815"),
            ("failure", "816323ec774214a4ea56833f8bcf5b8459a2a6eb6042388c7ff48ec2d515366f"),
            ("wrongly_challenged_0", "848baec625ac012ed938e272f7e64393321a9d74de6a3817b8bf5375f5282d5f"),
            ("wrongly_challenged_1", "848baec625ac012ed938e272f7e64393321a9d74de6a3817b8bf5375f5282d5f"),
            ("fold_0", "7b2875b1f1c8bab238ba34e23160978b16fa59f5fb09a6e9b67cb744ab0c3dd3"),
            ("fold_3", "a4746459538ab0ac7cf83d025303a95384d3e9d65666249072872f4c510de601"),
        ],
    );
}

#[test]
fn the_graph_of_a_contract_with_a_rest_and_no_equiv_is_pinned() {
    check(
        &graph(terms_no_equiv(7)),
        &[
        ("contract", "5120317dc1f0df8b878245a1eccd0ec68d61d9d3d5b2862c94c1807b659f027696c2"),
        ("default", "7a1e1cb6bb428b594c75397c12b1a777a22943fd8dac19ecb0343d74f7c3f4c0"),
        ("request", "f3282293114ccfa169929c1eb982d27309ed45c9f59c4c9e0c12fcaf621486e9"),
        ("request_timeout", "da9f22f0bfc294ed0b5fa7baaeeff28b1b3ba5a02e8328e0f5126fe6a14248c3"),
        ("respond", "12eb8410c2d10f5aa335d86e1e5f18631bcd5084119982ee2a814911aa143d04"),
        ("respond_timeout", "f1472e0a5008fe0296525972d4d34b8294a77f39454505af94fb8e654cd0a85d"),
        ("assert", "146d937909fbea2926fb6f04dd19d74a55992da0079501a2c572ca0955db00b6"),
        ("success", "d14996cdd515dd572dd076fa09c6b5978892b21606f4c4df8e15b3f25604578d"),
        ("challenge_assert", "eb1a4d1ec085f2d83425c6113fb4a327d6c5c2f97cdf15981bf5d3295e37d024"),
        ("failure", "92250c3a62d45417285d8a6e0ff0ad1c1df207b738e58118d45c3afca0753288"),
        ("wrongly_challenged_0", "0396f20be2bc842992b7128e9c0ca1eeb7bfb7ab987296d4c8d3051d543d5ec4"),
        ("wrongly_challenged_1", "0396f20be2bc842992b7128e9c0ca1eeb7bfb7ab987296d4c8d3051d543d5ec4"),
        ("fold_0", "dbef0a1344018295b52f5b38ff8e4c24d2795fd967abf3ce7c9b3af874ab253b"),
        ("fold_3", "3c01772045ebee31195435c43cdabd12cfd89f240ff3f8f8b9775bdd5a8892fb"),
        ],
    );
}

/// Only the terminals that pay a withdrawal differ: the contract, the
/// links, the default and the folds do not depend on the payouts' layout.
#[test]
fn no_equiv_changes_the_payout_terminals_only() {
    const PAYING: [&str; 4] = ["request_timeout", "respond_timeout", "success", "failure"];
    for rest in [0, 7] {
        let (old, new) = (table(&graph(terms(rest))), table(&graph(terms_no_equiv(rest))));
        assert_eq!(old.len(), new.len());
        for ((name, was), (_, now)) in old.iter().zip(&new) {
            assert_eq!(was != now, PAYING.contains(&name.as_str()), "{name} with rest {rest}");
        }
    }
}

/// π1 under a Winternitz key: the graph up to `respond`'s output (what the
/// user and the first links commit to) is the Lamport graph's; `respond`'s
/// output holds `assert`'s leaf, so it and every transaction after differ.
#[test]
fn the_graph_with_a_winternitz_pi1_is_pinned() {
    let wots = graph_with(terms(0), Pi1::Wots(WotsKey::new(&Seed::from_label("hub/prover")).public()));
    let (lamport_rows, wots_rows) = (table(&graph(terms(0))), table(&wots));
    let same = ["contract", "default", "request", "request_timeout", "fold_0", "fold_3"];
    let differ = ["respond", "respond_timeout", "assert", "success", "challenge_assert", "failure", "wrongly_challenged_0", "wrongly_challenged_1"];
    assert_eq!(lamport_rows.len(), same.len() + differ.len());
    for ((name, l), (wname, w)) in lamport_rows.iter().zip(&wots_rows) {
        assert_eq!(name, wname);
        assert_eq!(l == w, same.contains(&name.as_str()), "{name}");
        assert!(same.contains(&name.as_str()) || differ.contains(&name.as_str()), "{name}");
    }
    check(
        &wots,
        &[
            ("contract", "5120317dc1f0df8b878245a1eccd0ec68d61d9d3d5b2862c94c1807b659f027696c2"),
            ("default", "31d31d7e09fa7b4f1d54c26fcb1232445c99e67fb0ce9bbf0e6b75a74a45e91e"),
            ("request", "402a77a0a23e9a20aa6bfa3519dd8624c4567049f63fcf45f71b5b2696241c85"),
            ("request_timeout", "32b80cc82f58c0c451afd10fb839f8263ce06c8095875d868137fc96b1ed84cd"),
            ("respond", "180c9ed735ae1c195e2ac26de49546b601845cb92b1118ffafc60b6201bf3ed4"),
            ("respond_timeout", "9508ea96582429768287c32430c918b9aa10fdc0cf4b56524a9eeb2024e02dd5"),
            ("assert", "064852e9d48a28f2f02063646affe464edee8867b5f1c62695e4cb82c630c941"),
            ("success", "ffac2d388485c58d40e3f744d1aa6c8f1e657561fb39c835eaf909beca254455"),
            ("challenge_assert", "4c11f29adaed39d2e86c3874e762d84385714ff0f52ca4830bf28e0a80929527"),
            ("failure", "9d587bea6ae8dcb848a6d64e791fc4544eedf1c699c689da136a3785efdde762"),
            ("wrongly_challenged_0", "c1e12bf0d2135f1bd79aefcbd8350fe279d0c7909ebe91f013b16b56812c865f"),
            ("wrongly_challenged_1", "c1e12bf0d2135f1bd79aefcbd8350fe279d0c7909ebe91f013b16b56812c865f"),
            ("fold_0", "7b2875b1f1c8bab238ba34e23160978b16fa59f5fb09a6e9b67cb744ab0c3dd3"),
            ("fold_3", "a4746459538ab0ac7cf83d025303a95384d3e9d65666249072872f4c510de601"),
        ],
    );
}
