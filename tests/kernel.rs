use epoch_joinsplit::r1cs::{KernelCircuit, WitnessGenerator};

fn product() -> KernelCircuit {
    KernelCircuit::load(concat!(
        env!("CARGO_MANIFEST_DIR"),
        "/tests/fixtures/product.iwk"
    ))
    .unwrap()
}

#[test]
fn compiled_call_matches_binary_product_and_copy_constraints() {
    let kernel = product();
    let circuit = kernel.layout();
    assert_eq!(
        kernel.digest(),
        blake3::hash(include_bytes!("fixtures/product.iwk")).as_bytes()
    );
    circuit.prepare_operand_programs();
    let mut dense = vec![0; circuit.num_words()];
    for xy in 0u8..4 {
        for expected in 0..2 {
            let public = [1, expected];
            kernel.fill(&public, &[xy], &mut dense).unwrap();
            let valid = expected == u64::from(xy == 3);
            assert_eq!(circuit.check_satisfies(&public, &dense).is_ok(), valid);
            if valid {
                let altered = [1, expected ^ 1];
                dense[1] ^= 1;
                let err = circuit.check_satisfies(&altered, &dense).unwrap_err();
                assert!(err.contains("Copy port"), "{err}");
            }
        }
    }
}

#[test]
fn reject_malformed_private_data_and_wrong_storage() {
    let kernel = product();
    let mut values = vec![0; kernel.layout().num_words()];
    for malformed in [&[][..], &[4], &[1, 0]] {
        assert!(kernel.fill(&[1, 0], malformed, &mut values).is_err());
    }
    assert!(kernel.fill(&[1], &[0], &mut values).is_err());
    assert!(kernel.fill(&[1, 0], &[0], &mut []).is_err());
}
