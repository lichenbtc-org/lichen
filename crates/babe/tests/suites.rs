//! What is of one suite is refused by the other, without a panic on what the
//! other party may send; and a BN254 instance is what it was before there
//! was a second suite.

use lichen_babe::graph::{Graph, Pi1};
use lichen_babe::opening::{answer, check, choose, Garbler};
use lichen_babe::reveal::{check_presigs, extract, extract_wots, points, read_wots, reveal_args, wots_digits, AdaptorKeys, LamportKey, WotsKey};
use lichen_babe::setup::{check_opened, digits, instance, kept_msg, Instance, Secret, VALUES};
use lichen_babe::statement::{mock_prove, pi23_to_bytes, proof_from_bytes, proof_from_seal, proof_of, proof_to_bytes, Kind};
use lichen_babe::Suite;
use lichen_btc::keys::Seed;
use lichen_btc::secp256k1::Message;
use rand_chacha::ChaCha20Rng;
use rand_core::SeedableRng;

const SUITES: [(Suite, Suite); 2] = [(Suite::Bn254, Suite::Bls12_381), (Suite::Bls12_381, Suite::Bn254)];
const JOURNAL: [u8; 68] = [7; 68];

#[test]
fn a_suite_has_its_dimensions() {
    for (suite, digits, wots_bytes, message_digits) in [(Suite::Bn254, 254, 64, 128), (Suite::Bls12_381, 381, 96, 192)] {
        assert_eq!((suite.digits(), suite.input_bits(), suite.wots_bytes()), (digits, 2 * digits, wots_bytes));
        assert_eq!(suite.wots_params().message_digits, message_digits);
        assert_eq!(Kind::Mock(suite).suite(), suite);
        assert_eq!(Kind::Mock(suite).statement(&JOURNAL).suite(), suite);
        assert_eq!(mock_prove(suite, &JOURNAL).suite(), suite);
        assert_eq!(mock_prove(suite, &JOURNAL).pi1_bits().len(), suite.input_bits());
    }
    for kind in [Kind::Risc0([0; 32]), Kind::Sp1([0; 32])] {
        assert_eq!(kind.suite(), Suite::Bn254);
    }
}

#[test]
fn a_proof_of_one_suite_is_no_proof_of_the_other() {
    for (suite, other) in SUITES {
        let proof = mock_prove(suite, &JOURNAL);
        assert!(!Kind::Mock(other).verify(&JOURNAL, &proof));
        assert!(!Kind::Mock(other).statement(&JOURNAL).verify(&proof));
        assert_eq!(proof_from_bytes(other, &proof_to_bytes(&proof)), None);
        let (pi2, pi3) = pi23_to_bytes(&proof);
        assert_eq!(proof_of(other, &proof.pi1_bits(), &pi2, &pi3), None);
        assert_eq!(proof_of(suite, &mock_prove(other, &JOURNAL).pi1_bits(), &pi2, &pi3), None);
        let (pi2, pi3) = pi23_to_bytes(&mock_prove(other, &JOURNAL));
        assert_eq!(proof_of(suite, &proof.pi1_bits(), &pi2, &pi3), None);
    }
    assert!(proof_from_seal(Suite::Bn254, &[0; 384]).is_err());
    assert!(proof_from_seal(Suite::Bls12_381, &[0; 256]).is_err());
}

#[test]
fn an_instance_of_one_suite_is_refused_by_the_other() {
    let seed = [21; 32];
    let of = |suite: Suite| {
        let statement = Kind::Mock(suite).statement(&JOURNAL);
        let secrets = vec![[[1; 32]; VALUES]; suite.digits()];
        let (inst, msg) = instance(&seed, &secrets, &statement);
        (statement, secrets, inst, msg)
    };
    for (suite, other) in SUITES {
        let (statement, secrets, inst, msg) = of(suite);
        assert_eq!(inst.suite(), suite);
        assert!(inst.has_shape() && inst.is_msg(&msg));
        let bytes = inst.to_bytes();
        println!("{suite:?}: an instance is {} bytes ({:.2} MiB)", bytes.len(), bytes.len() as f64 / (1 << 20) as f64);
        assert_eq!(Instance::from_bytes(suite, &bytes).as_ref(), Some(&inst));
        assert_eq!(Instance::from_bytes(other, &bytes), None);

        let commitment = inst.commitment();
        assert!(check_opened(&commitment, &seed, &secrets, &statement));
        assert!(!check_opened(&commitment, &seed, &secrets, &Kind::Mock(other).statement(&JOURNAL)));
        assert!(!check_opened(&commitment, &seed, &vec![[[1; 32]; VALUES]; other.digits()], &statement));

        let proof = mock_prove(suite, &JOURNAL);
        let alien = mock_prove(other, &JOURNAL);
        let revealed: Vec<Secret> = vec![[1; 32]; suite.digits()];
        let error = |bits: &[bool], proof| kept_msg(&inst, 1, &[], &revealed, bits, proof).unwrap_err().to_string();
        assert!(error(&proof.pi1_bits(), &alien).contains("another suite"));
        assert!(error(&alien.pi1_bits(), &proof).contains("not of the instance's suite"));
        let tries = || vec![(1, Ok(bytes.clone()))];
        let mut failed = vec![];
        let none = lichen_babe::setup::answer(tries(), &[], &revealed, &alien.pi1_bits(), &alien, |_, e| failed.push(e.to_string()));
        assert!(none.is_none() && failed == ["not an instance"], "{failed:?}");
        assert!(lichen_babe::setup::answer(tries(), &[], &revealed, &alien.pi1_bits(), &proof, |_, _| ()).is_none());
        assert!(answer(vec![(1, Ok(bytes))], &[], &alien.pi1_bits(), &revealed, &proof, |_, _| ()).is_none());
    }
}

#[test]
fn an_instance_counting_other_field_elements_than_it_holds_is_refused() {
    for (suite, salt) in [(Suite::Bn254, 0), (Suite::Bls12_381, 32)] {
        for count in [1, 1 << 50, u64::MAX] {
            let empty = [vec![0; salt + 24], count.to_le_bytes().to_vec()].concat();
            assert_eq!(Instance::from_bytes(suite, &empty), None);
        }
        let statement = Kind::Mock(suite).statement(&JOURNAL);
        let (inst, _) = instance(&[21; 32], &vec![[[1; 32]; VALUES]; suite.digits()], &statement);
        let mut bytes = inst.to_bytes();
        let ands = u64::from_le_bytes(bytes[salt..salt + 8].try_into().unwrap()) as usize;
        let count = salt + 8 + 16 * ands + 16;
        bytes[count..count + 8].copy_from_slice(&(1u64 << 50).to_le_bytes());
        assert_eq!(Instance::from_bytes(suite, &bytes), None);
    }
}

#[test]
fn a_dealing_and_digits_of_one_suite_are_refused_by_the_other() {
    let rng = &mut ChaCha20Rng::seed_from_u64(1);
    let seed = Seed::from_label("alice/hp");
    for (suite, other) in SUITES {
        let g = Garbler::new(&seed, 4, 2, &Kind::Mock(suite), &JOURNAL);
        assert_eq!(g.dealing().commitments.len(), suite.digits());
        assert_eq!(g.reveal(&vec![0; suite.digits()]).len(), suite.digits());
        assert!(g.reveal(&vec![0; other.digits()]).is_empty());
        let kept = choose(4, 2, rng);
        let opened = g.open(&kept).unwrap();
        let commitments = vec![[0; 32]; 4];
        let err = check(&commitments, &kept, g.dealing(), &opened, &Kind::Mock(other), &JOURNAL, rng).unwrap_err();
        assert!(err.to_string().contains("another suite"), "{err}");
    }
}

#[test]
fn keys_signatures_and_presignatures_of_one_suite_are_refused_by_the_other() {
    let seed = Seed::from_label("hub");
    let sighash = Message::from_digest([3; 32]);
    let rng = &mut ChaCha20Rng::seed_from_u64(2);
    for (suite, other) in SUITES {
        let digits_of = |s: Suite| (0..s.digits()).map(|d| (d % VALUES) as u8).collect::<Vec<u8>>();
        let (lamport, wots) = (LamportKey::new(&seed, suite.digits()), WotsKey::new(suite, &seed));
        let alien_wots = WotsKey::new(other, &seed);
        let signed = wots.sign(&digits_of(suite));
        let alien_signed = alien_wots.sign(&digits_of(other));
        assert_eq!(wots_digits(&read_wots(&wots.public(), &signed).unwrap()), digits_of(suite));
        assert!(read_wots(&wots.public(), &alien_signed).is_none());
        assert!(read_wots(&alien_wots.public(), &signed).is_none());
        assert_eq!(Pi1::Wots(wots.public()).read(&alien_signed), None);
        let alien_plain: Vec<Vec<u8>> = LamportKey::new(&seed, other.digits()).sign(&digits_of(other)).iter().map(|p| p.to_vec()).collect();
        assert_eq!(Pi1::Lamport(lamport.public()).read(&alien_plain), None);
        assert!(Graph::read_assert(suite, &alien_plain).is_none());

        let (_, dealing) = lichen_babe::vsss::deal(other.digits(), 1, rng);
        let adaptor = AdaptorKeys::new(&seed, other.digits());
        let presigs = adaptor.presign(&sighash, &points(&dealing));
        assert!(!check_presigs(&AdaptorKeys::new(&seed, suite.digits()).public(), &sighash, &points(&dealing), &presigs));
        let preimages = LamportKey::new(&seed, other.digits()).sign(&digits_of(other));
        let sigs = vec![lichen_btc::secp256k1::schnorr::Signature::from_slice(&[1; 64]).unwrap(); other.digits()];
        assert_eq!(extract(&lamport.public(), &presigs, &reveal_args(&preimages, &sigs)), None);
        let args: Vec<Vec<u8>> = signed.into_iter().chain(sigs.iter().map(|s| s.as_ref().to_vec())).collect();
        assert_eq!(extract_wots(&wots.public(), &presigs, &args), None);
    }
    assert_eq!(digits(&[true, false, false, true]), [1, 2]);
}

/// A BLS12-381 instance as it commits with its salt, under the tags of its
/// own suite: the same fixed seeds and shares as BN254's below.
#[test]
fn a_bls12_381_instance_commits_to_its_salted_form() {
    let (kind, shares) = (Kind::Mock(Suite::Bls12_381), vec![[[1; 32]; VALUES]; Suite::Bls12_381.digits()]);
    let (inst, _) = instance(&[21; 32], &shares, &kind.statement(&JOURNAL));
    assert_eq!(inst.to_bytes().len(), 65_644_392);
    assert_eq!(hex::encode(inst.commitment()), "7dbc0e43fc7f09a13658831f23fd35cd46a3f1b97602ab77bcb7b9807eb3cc88");
    let g = Garbler::new(&Seed::from_label("alice/hp"), 4, 2, &kind, &JOURNAL);
    assert_eq!(hex::encode(g.instance(1).commitment()), "638f38bf86b59e7aff7383430ff5a32946f0676d14b1f576fd52ddf8469f1341");
}

/// Computed at 9689ec5, before the second suite: an instance of a fixed
/// seed and fixed shares, and the first of a garbler of a fixed seed (its
/// dealing's too), on the mock statement.
#[test]
fn a_bn254_instance_commits_as_before() {
    let (kind, shares) = (Kind::Mock(Suite::Bn254), vec![[[1; 32]; VALUES]; Suite::Bn254.digits()]);
    let (inst, _) = instance(&[21; 32], &shares, &kind.statement(&JOURNAL));
    assert_eq!(hex::encode(inst.commitment()), "168396b230c359cc87483ea611a5b90a447e5a994e60c48bfb0dcf4ce9443c54");
    let g = Garbler::new(&Seed::from_label("alice/hp"), 4, 2, &kind, &JOURNAL);
    assert_eq!(hex::encode(g.instance(1).commitment()), "e38715f58757bdda1e60d7dfdbeb3fee991047ee2debf1e2228307623b4ddef2");
}
