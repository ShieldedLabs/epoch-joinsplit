use orchard::circuit::RecoveryBenchmarkFixture;

fn run(preparing: Instant, _: usize) {
    let fixture = RecoveryBenchmarkFixture::build();
    assert_eq!(fixture.packed_words(), 32768);
    measure(
        preparing,
        || fixture.prove().unwrap().to_bytes(),
        |bytes| assert!(fixture.decode_and_verify(bytes)),
    );
}
