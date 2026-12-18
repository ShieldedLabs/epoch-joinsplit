# Reviewing Recovery

Open [AuditContract.lean](AuditContract.lean) to inspect the circuit, inner
reduction, outer argument, composed protocol and byte-level extraction.
In a Lean editor, place the cursor on each `#print` or `#check` to read its
definition or type. Jump to the declaration for the proof. Run `./check proofs`
from the repository root to check this file and the individual audits.

## Circuit

[Circuit.lean](Review/Circuit.lean) defines two witness relations.
`R1CS.Satisfies` checks the public prefix, multiplication equations and linear
copy equations. `IronwoodJoinSplit.Satisfies` checks a transfer against the same
public bytes using the shared [opening predicate](../lean/Security/Opening.lean).
`CheckedCircuit.sound` proves that decoding any satisfying assignment yields a
valid transfer. `CheckedCircuit.complete` proves that every valid transfer has
a satisfying assignment that decodes back to it. Follow
[transferRules and Sequential.defined](../lean/Spec/RecoveryJoinSplit.lean)
for the full transaction relation.

Section 4 names `circuits/recovery.iwk`. [`recovery_faithful`](Review/Proof/Circuit.lean)
proves both directions for the matrices returned by `readCircuit`.
The [checker](../lean/Proofs/Recovery/Check.lean) compares the certified
layout's encoding to the file byte for byte. Run `./check review` to
reproduce the artifact and parameter checks.

## Proof system

[ProofSystem.lean](Review/ProofSystem.lean) fixes one key, decoder and placement.
Read `HonestAcceptance` to follow a satisfying assignment through the sender
and the [composed verifier](Review/Verifier.lean). Read `WitnessKnowledge`
to follow an accepted proof and the oracle history back to an assignment
and a transfer for the same public bytes. [FailureBound](Review/Knowledge.lean)
defines the event whose probability Lean bounds. `loadSession` returns these
guarantees together with the cost bound for transfer extraction, honest
completeness and statistical zero knowledge.

`loadSession_reads_circuit` proves that the session uses exactly the matrices
returned by `readCircuit`. [`solves_iff_satisfies`](Review/Proof/Circuit.lean)
proves that the packed witness relation agrees with `R1CS.Satisfies` for
the same public input and the same witness bits.

## Optional offline readers

Start with the [security boundary](../SECURITY.md). For a Markdown reader,
run `./check security` from the repository root with elan and Python 3.10
or later. To include the standalone HTML readers, use this sequence instead.

```sh
python3 -m venv .venv
. .venv/bin/activate
python3 -m pip install markdown-it-py Pygments
./check security
```

For the circuit, open `target/review/circuit.html` or `target/circuit.md`.
These collect the definitions reached from the checked result. The parameter
tables appear separately.

## Recovery

Open
**`target/review/index.html`** or `target/guarantees.md` for the statements and the
definitions they reach. The HTML file includes Lean signatures and links
between the definitions. You can read it offline.
The [proof guide](../docs/verification/knowledge.md) explains the models,
the numerical bounds and the scope of each guarantee.

Start at [`loadSession`](Review/ProofSystem.lean). Read **Knowledge soundness**,
**Honest acceptance**, **R1CS witnesses** and **Zero knowledge** in order. Shared definitions
appear once. The overview separates each chapter's total from the lines it
adds. The appendix collects the Orchard arrays for `./check parameters`.

After the R1CS chapter, the last guarantee
adds just [the game and real experiment](Review/Protocol/ZeroKnowledge.lean)
and [the sampler interface](Review/Observation.lean). [AuditReview](AuditReview.lean)
traces each statement independently. The [reader generator](../tools/knowledge.py)
checks their combined coverage and flags changes in the definitions added by
zero knowledge.

The optional `target/review/components.html` and `target/components.md`
cover the outer experiments and the intermediate sender comparison.

| Question | Source |
| --- | --- |
| Which columns change and how are they decoded? | [Basis](Review/Protocol/Basis.lean), [Shear](Ironwood/Outer/Shear.lean) |
| Do the tap indices match the privacy argument? | [LinkShear](Review/Protocol/LinkShear.lean) |
| Where does the verifier use the encoders? | [Extract](Review/Protocol/Extract.lean), [shared verifier](Review/Verifier.lean) |
| How does the sender move from the bridge to the folds? | [Entry, inner proof and bridge](Review/Sender/Attempt.lean), [Outer stages](Review/Protocol/Session.lean) |
| Where are the three guarantees tied to the same checked circuit? | [Proof system](Review/ProofSystem.lean), [Complete](Review/Protocol/Complete.lean), [ZeroKnowledge](Review/Protocol/ZeroKnowledge.lean) |
| What changes when the observer sees a refusal? | [ZeroKnowledge](Review/Protocol/ZeroKnowledge.lean), [Observation](Review/Observation.lean) |
| How is the witness removed? | [Inner proof and bridge](Review/Protocol/Prefix.lean), [public replay](Review/Protocol/Simulation/Playback.lean), [masked word](Review/Protocol/Simulation/Comparison.lean) |
| How does the simulator preserve prior answers and handle refusal? | [Sampler](Review/Protocol/Simulation/Sampler.lean), [Normalize](Review/Protocol/Simulation/Normalize.lean) |
| What does the separate outer simulator cover? | [Adaptive](Review/Protocol/Adaptive.lean), [OuterView](Review/Protocol/OuterView.lean) |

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
| `./check compression` | [single-oracle byte verifier](../docs/verification/compression.md) and extractor |
| `./check rust` | [Rust translation and correspondence](AuditRust.lean), requiring [Charon and Aeneas](../docs/verification/compression.md) |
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
| `./check privacy-sample` | [Sampled disclosures and hidden leaves](../docs/verification/knowledge.md#sampling-the-rust-sender) on three challenge tapes |
