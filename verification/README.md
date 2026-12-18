# Reviewing Recovery

For the complete statement on the shared typed oracle, run `./check security`
from the repository root. Read `target/system.md` and `target/system-verifier.md`,
or open `target/review/index.html` when the HTML dependencies are installed.
The reader follows the types and definitions Lean actually uses, across both
packages and Drift. It counts shared definitions once.

## Start with the returned system

[System](Review/System.lean) contains the two loaders. A successful
`loadVerifier` returns one checked system and proves that its verifier
equals the algorithm below. Start at `System.Secure` in the contract.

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

## Follow a proof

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

Run `./check proofs` for the Lean builds and audits. The translated verifier
has a separate [toolchain and check](../docs/verification/compression.md).
