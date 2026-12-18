# Reviewing Recovery

Start with the [security boundary](../SECURITY.md). For a Markdown reader,
run `./check security` from the repository root with elan and Python 3.10
or later. To include the standalone HTML readers, use this sequence instead.

```sh
python3 -m venv .venv
. .venv/bin/activate
python3 -m pip install markdown-it-py Pygments
./check security
```

## RSM4

The [transfer example](../examples/transfer.rs) uses RSM4. Open
**`target/review/rsm4.html`** or `target/rsm4.md` for the statements and the
definitions they reach. The HTML file includes Lean signatures and links
between the definitions. You can read it offline.
The [proof guide](../docs/verification/rank-free.md) explains the models,
the numerical bounds and the scope of each guarantee.

Start at [`loadSession`](Review/RSM4/Load.lean). Read **Knowledge soundness**,
**Honest acceptance** and **Zero knowledge** in order. Shared definitions
appear once. The overview separates each chapter's total from the lines it
adds. The appendix collects the Orchard arrays for `./check parameters`.

If you have already reviewed extraction and acceptance, the last guarantee
adds just [the game and real experiment](Review/RSM4/ZeroKnowledge.lean)
and [the sampler interface](Review/Observation.lean). [AuditReview](AuditReview.lean)
traces the three guarantees independently. The [reader generator](../tools/knowledge.py)
checks their combined coverage and flags changes in the definitions added by
zero knowledge.

The optional `target/review/rsm4-components.html` and `target/rsm4-components.md`
cover the outer experiments and the intermediate sender comparison.

| Question | Source |
| --- | --- |
| Which columns change and how are they decoded? | [Basis](Review/RSM4/Basis.lean), [Shear](Ironwood/Outer/Shear.lean) |
| Do the tap indices match the privacy argument? | [LinkShear](Review/RSM4/LinkShear.lean) |
| Where does the verifier use the new encoders? | [Extract](Review/RSM4/Extract.lean), [shared verifier](Review/Verifier.lean) |
| Which steps do the two senders share? | [Entry, inner proof and bridge](Review/Sender/Attempt.lean), [RSM4 outer stages](Review/RSM4/Session.lean) |
| Where are the three guarantees tied to the same checked circuit? | [Load](Review/RSM4/Load.lean), [Complete](Review/RSM4/Complete.lean), [ZeroKnowledge](Review/RSM4/ZeroKnowledge.lean) |
| What changes when the observer sees a refusal? | [ZeroKnowledge](Review/RSM4/ZeroKnowledge.lean), [Observation](Review/Observation.lean) |
| How is the witness removed? | [Inner proof and bridge](Review/RSM4/Prefix.lean), [public replay](Review/RSM4/Simulation/Playback.lean), [masked word](Review/RSM4/Simulation/Comparison.lean) |
| How does the simulator preserve prior answers and handle refusal? | [Sampler](Review/RSM4/Simulation/Sampler.lean), [Normalize](Review/RSM4/Simulation/Normalize.lean) |
| What does the separate outer simulator cover? | [Adaptive](Review/RSM4/Adaptive.lean), [OuterView](Review/RSM4/OuterView.lean) |

## RSM3

Open **`target/review/index.html`** for the guarded RSM3 system. This single file includes the statement,
the verifier, Lean signatures and parameter tables. It follows the definitions
Lean actually uses across both packages and Drift, counting shared lines once.
Read through **Verifier** for the algorithm. **Parameters** contains the
Orchard arrays, which are counted separately.

For source links, use `target/system.md` and `target/system-verifier.md`.
The dependency paths are in `target/system-paths.md`. The [source guides](../docs/readers/)
supply the prose. The build fills in the statements and definitions.

### Start with the returned system

[System](Review/System.lean) contains the two loaders. A successful
`loadVerifier` returns one checked system and proves that its verifier
equals the [high-level algorithm](Review/Verifier.lean). Start at `System.Secure` in the contract.

| Question | Definitions |
| --- | --- |
| Which equations must a witness satisfy? What counts as failure? | [Contract](Review/Contract.lean) |
| What can the observer see on release or refusal? | [Observation](Review/Observation.lean) |
| What must the extractor recover, and what can it use? | [Knowledge](Review/Knowledge.lean), [Payload](Review/Payload.lean), [Cost](Review/Cost.lean) |
| Which checks does the verifier run? | [Verifier](Review/Verifier.lean), [Inner](Review/Inner.lean) |

[AuditContract](AuditContract.lean) checks that the contract imports no
loaders or supporting Review subdirectories. [AuditReview](AuditReview.lean)
traces the statements for the reader. [AuditDependencies](AuditDependencies.lean)
separately traces the proofs and records which parts of Drift they use.

### Follow a proof

[Proof/System](Review/Proof/System.lean) assembles the guarantees.
[Load](Review/Load.lean) exposes narrower results for individual experiments.
The supporting files are grouped by the part of the experiment they describe.

| Directory | Contents |
| --- | --- |
| [Proof](Review/Proof/) | Extractor cost, verifier equivalence and the proof of the system contract |
| [Sender](Review/Sender/) | Honest attempt, inner messages, batching and completeness |
| [Outer](Review/Outer/) | Outer prover, replay and extraction |
| [Commitment](Review/Commitment/) | Forests, leaves and hiding |
| [Challenges](Review/Challenges/) | Challenge draws, logs and their distributions |
| [Rank](Review/Rank/) | Public release rule, refusal probability and guarded session |
| [Simulation](Review/Simulation/) | Adaptive observer and changes of experiment |

## Package boundaries

- The [specification and circuit](../lean/README.md) build independently of Drift.
- [Ironwood](Ironwood/) implements the protocol. [BinaryR1CS](Ironwood/BinaryR1CS/)
  supplies the gate and copy equations and composes the [Drift reductions](../docs/verification/drift.md).
- [Boundary](Boundary/) links the protocol to the circuit. [Compression](Boundary/Compression/)
  studies extraction with one ideal compression oracle. [Rust](Rust/) checks the
  conditional correspondence with the translated verifier.
- [Privacy](Privacy/) also covers a separate experiment with ideal leaf hashing.
  Its [local simulator](Privacy/Ideal/) belongs to that experiment.

## Reproduce the checks

Run these commands from the repository root. The first group needs no
generated circuit.

| Command | What to inspect |
| --- | --- |
| `./check proofs` | Both Lean packages, theorem axioms, [Drift dependencies](../docs/verification/drift.md) and the security reader |
| `./check inner` | [Inner reduction](../docs/verification/inner.md) and its [paper](../docs/protocol/inner.pdf) |
| `./check outer` | [Reed–Solomon agreement and extraction](AuditRS.lean) |
| `./check reference` | [Typed verifier](../docs/verification/knowledge.md) and the extractor behind the knowledge claim |
| `./check compression` | RSM3 [single-oracle byte verifier](../docs/verification/compression.md) and extractor |
| `./check rust` | RSM3 [Rust translation and correspondence](AuditRust.lean), requiring [Charon and Aeneas](../docs/verification/compression.md) |
| `./check pricing` | [Schedule](../benchmarks/codes/schedule.csv) and calculated wire costs |
| `./check docs` | Documentation links and the published proof size |

Run `./check prepare` once before this group.

| Command | What to inspect |
| --- | --- |
| `./check review` | Certified kernel, packed image, parameters and the complete reader |
| `./check circuit` | [Circuit proofs](../docs/verification/circuit.md), exported fixtures and byte-for-byte kernel comparison |
| `./check parameters` | [Orchard constants](../lean/Tests/Parameters.lean) against the generated table |
| `./check fit` | Coverage of the Lean verifier’s public placement |
| `./check placement` | Rust allocation checked in Lean against the circuit and mask layout |
| `./check integration` | Rust tests, deterministic proof vector and rejection cases |
| `./check privacy` | Ideal privacy bound, fold dimensions, position checks and fixture replay |
| `./check privacy-sample` | [Sampled disclosures and hidden leaves](../docs/verification/rank.md#sampling-the-rust-sender) on two challenge tapes |

For the concrete sender and simulator, see `target/recovery.md`. The separate
outer experiments are in `target/guarded.md` and `target/outer.md`. The ideal
privacy comparison is in `target/knowledge.md`.
