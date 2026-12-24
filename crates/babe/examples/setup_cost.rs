//! The setup's cost at an operating point: `cargo run --release -p
//! lichen-babe --example setup_cost [N M [bn254]]` (default 78 10, BABE's
//! smallest VSSS point, on BLS12-381). The hub deals the shares and builds
//! N instances; Alice checks the N − M opened ones' shares and rebuilds
//! them; the M kept are what she stores. Instances are built on all cores.
//! On the mock statement: the statement doesn't change the instance's size
//! or time.

use std::time::Instant;

use ark_std::rand::{rngs::StdRng, SeedableRng};
use lichen_babe::setup::{check_opened, instance, par, Secret, VALUES};
use lichen_babe::statement::Kind;
use lichen_babe::vsss::deal;
use lichen_babe::Suite;

fn main() {
    let mut args: Vec<String> = std::env::args().skip(1).collect();
    let suite = if args.last().is_some_and(|a| a == "bn254") {
        args.pop();
        Suite::Bn254
    } else {
        Suite::Bls12_381
    };
    let args: Vec<usize> = args.iter().map(|a| a.parse().expect("N M")).collect();
    let (n, m) = match args[..] {
        [n, m] => (n, m),
        _ => (78, 10),
    };
    let rng = &mut StdRng::seed_from_u64(5);
    let statement = Kind::Mock(suite).statement(b"setup_cost");
    println!("{suite:?}, (N, M) = ({n}, {m}), {} cores", std::thread::available_parallelism().map_or(1, |c| c.get()));

    let t = Instant::now();
    let (dealer, dealing) = deal(suite.digits(), n - m, rng);
    println!("hub: dealt {} polynomials of degree {} in {:.1?}", VALUES * suite.digits(), n - m, t.elapsed());
    let seeds: Vec<[u8; 32]> = (0..n as u64).map(|i| core::array::from_fn(|k| i.to_le_bytes().get(k).copied().unwrap_or(1))).collect();
    let shares: Vec<Vec<[Secret; VALUES]>> = (1..=n as u64).map(|i| dealer.shares(i)).collect();
    let t = Instant::now();
    let commitments = par(n, |i| instance(&seeds[i], &shares[i], &statement).0.commitment());
    let hub = t.elapsed();
    println!("hub: {n} instances built and committed in {hub:.1?}");

    // Alice keeps the last M; the hub opens the first N − M
    let opened: Vec<(u64, Vec<[Secret; VALUES]>)> = (0..n - m).map(|i| (i as u64 + 1, shares[i].clone())).collect();
    let t = Instant::now();
    assert!(dealing.verify(&opened, rng));
    let vsss = t.elapsed();
    let t = Instant::now();
    let ok = par(n - m, |i| check_opened(&commitments[i], &seeds[i], &shares[i], &statement));
    assert!(ok.iter().all(|b| *b));
    let alice = t.elapsed();
    println!("alice: {} opened shares checked in {vsss:.1?}, the instances rebuilt in {alice:.1?}", n - m);

    let size = instance(&seeds[n - 1], &shares[n - 1], &statement).0.to_bytes().len();
    let commit_bytes = dealing.commitments.len() * VALUES * (n - m + 1) * 33;
    println!(
        "alice stores {m} instances: {:.0} MiB, and the commitments: {:.1} MiB",
        (m * size) as f64 / (1 << 20) as f64,
        commit_bytes as f64 / (1 << 20) as f64
    );
    println!("setup in all (one machine, both parties): {:.1?}", hub + vsss + alice);
}
