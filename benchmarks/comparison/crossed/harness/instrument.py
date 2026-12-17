"""Insert per-process timers into staged copies only. One proof per process."""
from pathlib import Path


def patch(path, *pairs):
    text = path.read_text()
    for anchor, replacement in pairs:
        if text.count(anchor) != 1:
            raise ValueError(f"{path} has {text.count(anchor)} copies of {anchor!r}")
        text = text.replace(anchor, replacement)
    path.write_text(text)


def add(path, text):
    with path.open("a") as f:
        f.write("\n" + text + "\n")


def timer():
    return "let phase_clock = std::time::Instant::now();\n"


def stop(i):
    return f"crate::record({i},phase_clock);\n"


def before(pattern, code):
    return pattern, code + pattern


def tick(pattern, i):
    return before(pattern, stop(i) + timer())


def instrument(crate: Path, driver: Path, hinoki: bool, phone: bool):
    src = crate / ("pinned/halo2_proofs/src" if hinoki else "src")
    add(
        src / "lib.rs",
        """
/// Nanoseconds per phase for one proof and verification.
pub static PROFILE: [std::sync::atomic::AtomicU64; 20] =
    [const {std::sync::atomic::AtomicU64::new(0)};20];
fn record(i:usize, start:std::time::Instant){
    PROFILE[i].fetch_add(start.elapsed().as_nanos() as u64, std::sync::atomic::Ordering::Relaxed);
}
""",
    )
    profile = (
        "orchard" if hinoki else "epoch_joinsplit"
    ) + "::PROFILE.each_ref().map(|x|x.load(std::sync::atomic::Ordering::Relaxed))"
    if phone:
        patch(driver, before('"samples":samples', '"phase_ns":' + profile + ","))
    else:
        patch(
            driver, before("    println!(", '    println!("{:?}",' + profile + ");\n")
        )
    if not hinoki:
        patch(
            src / "composition/recovery.rs",
            before("let mut inner_bridge_ms = 0.;", "crate::record(0,start);\n"),
            before(
                "let (claim, responses) = bridge::prove(",
                "crate::record(3,t);\n" + timer(),
            ),
            before("inner_bridge_ms = t.elapsed()", stop(4)),
            before("let entry = self.outer.bind_first(", timer()),
            tick("let chals = crate::inner::verify_inner_transcript", 8),
            tick("let crossing = bridge::verify_crossing(", 6),
            tick("let (claim, h) =", 7),
            tick("let eq = crate::eq::eq_table_boolean(&claim.folds);", 8),
            tick("let outer = claim.terminal(", 9),
            before("if linear.xor(outer) != claim.target", stop(10)),
        )
        patch(
            src / "outer/protocol.rs",
            before("let commitment = code.commit(&word);", timer()),
            before(
                "io.digest(commitment.root());",
                "crate::record(if code.id==0 {1}else{2},phase_clock);\n",
            ),
            before("let mut entry = Entry::bind(io, &self.encoders[0]", timer()),
            before("let application = app(&mut io.channel", stop(5)),
            before("let weights = MaskWeights::draw(self.masks", timer()),
            (
                "return claim.finish(&exit.folded);",
                "let result = claim.finish(&exit.folded);\n"
                + stop(5)
                + "return result;",
            ),
        )
        patch(
            src / "composition/bridge.rs",
            before("let term = crate::frobenius::evaluate::contract(", timer()),
            before("sum.xor(term)", stop(11)),
        )
    else:
        add(crate / "orchard/src/lib.rs", "pub use halo2_proofs::PROFILE;")
        hi = src / "plonk/hinoki"
        patch(
            hi / "proof/prover.rs",
            before('stage("fp64 synthesis start");', timer()),
            tick("let commitment = CommittedWitness::new", 0),
            tick('stage("fp64 commit");', 1),
            tick('stage("fp64 Pallas reductions");', 3),
            tick("let opening = self", 4),
            before('stage("fp64 opening");', stop(5)),
        )
        patch(
            hi / "proof/verifier.rs",
            before("self.accepts_instance(instance).then_some", timer()),
            tick("let terminal = self.bits.verify", 6),
            tick("self.opening(proof.root", 7),
            before("self.opening(proof.root", "let out = "),
            (
                ".verify(self.opening, &claim, &proof.opening)",
                ".verify(self.opening, &claim, &proof.opening);\n" + stop(8) + "out",
            ),
        )
        patch(
            hi / "pcs/mod.rs",
            before("let proof = beep::prove(", timer()),
            before("let mut opening = opening.into_bytes();", stop(15)),
            before(
                "let mut reduction = self.exchange(FP64_REDUCTION_DOMAIN, Wire::Verify",
                timer(),
            ),
            tick(
                'let mut opening = self.exchange("Halo2 BitZ ring switch v1", Wire::Verify',
                12,
            ),
            (
                "beep::verify(self.policy, claim, opening.remaining()).then_some(())",
                stop(13)
                + timer()
                + "let out=beep::verify(self.policy, claim, opening.remaining()).then_some(());\n"
                + stop(14)
                + "out",
            ),
        )
        patch(
            hi / "proof/reductions/fp64_bit_sumcheck.rs",
            before("let weight = self.evaluate_weights(&weights, &point);", timer()),
            (
                "let weight = self.evaluate_weights(&weights, &point);",
                "let weight = self.evaluate_weights(&weights, &point);\n" + stop(10),
            ),
        )
        patch(
            hi / "proof/reductions/masked_pallas.rs",
            before("gates.project_factors(relation, &point, eta, batch,", timer()),
            before(
                "exchange.finish(claim)", "if values.is_none() { " + stop(9) + " }\n"
            ),
        )
        patch(
            hi / "pcs/mod.rs",
            before(
                "let binary = self.masked_binary_claim(&mut opening, None)?;",
                "let binary_clock = std::time::Instant::now();\n",
            ),
            (
                "let binary = self.masked_binary_claim(&mut opening, None)?;",
                "let binary = self.masked_binary_claim(&mut opening, None)?;\ncrate::record(16,binary_clock);",
            ),
            before(
                "let (weights, target) =\n            ring_switch::reduce_masked(&mut opening, self.shape, claim, self.binary_masks, None)?;",
                "let ring_clock = std::time::Instant::now();\n",
            ),
            before("crate::record(13,phase_clock);", "crate::record(17,ring_clock);\n"),
        )
        b = hi / "proof/reductions/binary_sumcheck.rs"
        patch(
            b,
            before("let mut claim = project(", timer()),
            before(
                "claim.mask_weights = mask_weights;",
                "if prover.is_none() { " + stop(18) + " } else { " + stop(19) + " }\n",
            ),
        )
