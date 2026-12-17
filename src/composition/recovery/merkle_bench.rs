//! Timing and dense witness checks for the two alternative Merkle layouts.
//! Only the test harness accepts their digests.
use super::*;
use crate::{
    composition::elevate_current_thread_qos, r1cs::WitnessGenerator, recovery::parse_public_words,
};

#[test]
#[ignore = "run lake exe export_merkle_bench first"]
fn compare_merkle_layouts() -> Result<(), String> {
    elevate_current_thread_qos();
    let public = parse_public_words(include_bytes!("../../../fixtures/recovery/public.bin"))?;
    let private = include_bytes!("../../../fixtures/recovery/private.bin");
    let setup = generate_setup()?;
    let variants = [
        (
            "parent",
            "circuits/recovery.iwk",
            include_str!("../../../fixtures/recovery/kernel.blake3").trim(),
        ),
        (
            "fused",
            "circuits/recovery-fused.iwk",
            "47da938ba42171f1a5b861565a73915716c0716ad066264c16e7011ac9441b07",
        ),
        (
            "separate",
            "circuits/recovery-separate.iwk",
            "6a0739bcd07066ace190f00c8d181ae4bb4e6163ae6cf291a79897747925ca08",
        ),
    ];
    let mut kernels = Vec::new();
    let mut expected_digests = None;
    for (name, path, pin) in variants {
        let kernel = KernelCircuit::load(path)?;
        assert_eq!(
            blake3::Hash::from_bytes(*kernel.digest()).to_hex().as_str(),
            pin
        );
        let c = kernel.layout();
        let words: usize = c
            .groups
            .iter()
            .map(|g| g.invocations * c.defs[g.chip_idx].word_stride())
            .sum();
        let packets: usize = c
            .groups
            .iter()
            .map(|g| g.invocations * c.defs[g.chip_idx].packets())
            .sum();
        println!(
            "{name} copies={} ports={} allocated_words={words} allocated_packets={packets}",
            c.scalar_copy_eq,
            c.whole_ports + c.run_ports
        );
        let mut w = vec![0; c.num_words()];
        kernel.fill(&public, private, &mut w)?;
        c.check_satisfies(&public, &w)?;
        let hash = c
            .groups
            .iter()
            .find(|g| {
                matches!(
                    c.defs[g.chip_idx].name.as_str(),
                    "blake3Compress" | "blake3Merkle"
                )
            })
            .unwrap();
        assert_eq!(hash.invocations, 66);
        let def = &c.defs[hash.chip_idx];
        let offset = def.output_span(0, 256).unwrap() as usize - 1;
        assert_eq!(offset % 64, 0);
        let digests: Vec<[u64; 4]> = (0..hash.invocations)
            .map(|i| {
                let start = hash.word_base + i * def.word_stride() + offset / 64;
                w[start..start + 4].try_into().unwrap()
            })
            .collect();
        if let Some(expected) = &expected_digests {
            assert_eq!(&digests, expected, "{name} changed a path digest");
        } else {
            expected_digests = Some(digests);
        }
        if name == "fused" {
            // Reverse the first internal node without changing its selected left half.
            w[hash.word_base + def.word_stride() + 14] ^= 1;
            assert!(c.check_satisfies(&public, &w).is_err());
        }
        let prepared = if name == "parent" {
            RecoveryCircuit::compile(kernel)?
        } else {
            RecoveryCircuit::compile_pinned(kernel, pin)?
        };
        prepared.prepare_operand_programs();
        kernels.push(prepared);
    }
    let keys = kernels
        .iter()
        .map(|k| RecoveryKey::new(k, &setup))
        .collect::<Result<Vec<_>, _>>()?;
    let workers = std::env::var("MERKLE_WORKERS")
        .unwrap_or_else(|_| "8".into())
        .parse::<usize>()
        .map_err(|_| "invalid MERKLE_WORKERS")?;
    println!("workers={workers}");
    let provers = keys
        .iter()
        .map(|k| k.prover(workers))
        .collect::<Result<Vec<_>, _>>()?;
    println!("layout,run,bytes,witness_ms,inner_bridge_ms,outer_ms,prove_ms,verify_ms");
    // Warm each layout once. Balance order over all six permutations.
    let orders = [
        [0, 1, 2],
        [2, 1, 0],
        [1, 2, 0],
        [0, 2, 1],
        [2, 0, 1],
        [1, 0, 2],
    ];
    for run in 0..=30 {
        for i in orders[run % orders.len()] {
            let start = Instant::now();
            let (proof, t) = provers[i].prove_with_timings(&public, private)?;
            let prove_ms = start.elapsed().as_secs_f64() * 1000.;
            let start = Instant::now();
            keys[i].verify(&public, &proof)?;
            let verify_ms = start.elapsed().as_secs_f64() * 1000.;
            println!(
                "{},{run},{},{:.3},{:.3},{:.3},{prove_ms:.3},{verify_ms:.3}",
                variants[i].0,
                proof.len(),
                t.witness_ms,
                t.inner_bridge_ms,
                t.outer_ms
            );
        }
    }
    Ok(())
}
