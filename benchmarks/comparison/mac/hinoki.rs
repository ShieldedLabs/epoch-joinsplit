use orchard::circuit::RecoveryBenchmarkFixture;

fn run(_: usize) {
    let fixture = RecoveryBenchmarkFixture::build();
    assert_eq!(fixture.packed_words(), 32768);
    measure(
        || fixture.prove().unwrap().to_bytes(),
        |bytes| assert!(fixture.decode_and_verify(bytes)),
    );
}
