# Lean sources for Recovery JoinSplit

This package contains the transaction specification, circuit compiler,
correctness proofs and security definitions. The [verification package](../verification)
builds on it to prove properties of the inner and outer arguments and the
composed protocol.

Read [Circuit.lean](../verification/Review/Circuit.lean) for the R1CS and
specification, then [ProofSystem.lean](../verification/Review/ProofSystem.lean)
for proving and extracting a witness to that R1CS. [AuditContract.lean](../verification/AuditContract.lean)
checks both and the component theorems.

| Question | Lean source |
| --- | --- |
| Which transfers open the 200 public bytes? | [Statement, transfer and rules](Spec/RecoveryJoinSplit.lean), [opening predicate](Security/Opening.lean) |
| Do the R1CS and the specification agree for each witness? | [Definitions and bridge](../verification/Review/Circuit.lean), [proof and loader](../verification/Review/Proof/Circuit.lean) |
| Which circuit does the bridge certify? | [Section 4](../verification/Review/Circuit.lean), [matrix construction](../verification/Review/Key.lean), [artifact check](Proofs/Recovery/Check.lean) |
| What does the inner argument reduce to? | [Inner verifier](../verification/Review/Inner.lean), [inner theorem](../verification/Boundary/InnerSoundness.lean) |
| How does the inner equation become the outer claim? | [Bridge](../verification/Boundary/Reference.lean), [combined equation and verifier](../verification/Review/Verifier.lean) |
| How are the three outer stages checked? | [Folding and terminal check](../verification/Boundary/VerifyOuter.lean), [Reed–Solomon knowledge](../verification/Ironwood/Outer/ReedSolomon.lean) |
| What does the composed proof system guarantee? | [Typed oracle session](../verification/Review/ProofSystem.lean), [extraction](../verification/Review/Protocol/Extract.lean), [acceptance](../verification/Review/Protocol/Complete.lean), [privacy](../verification/Review/Protocol/ZeroKnowledge.lean) |
| How far does the result extend to proof bytes and Rust? | [Ideal compression](../verification/AuditCompression.lean), [translated verifier](../verification/Rust/Prepared.lean) |

Run `./check proofs` from the repository root for the Lean builds and audits.
Run `./check review` for the concrete circuit and parameters, and `./check rust`
for the translated verifier. The [security boundary](../SECURITY.md) describes
the assumptions of each result.

<details>
<summary>How the compiled circuit is checked</summary>

[loadCircuit](../verification/Review/Proof/Circuit.lean) returns the checked
matrices, decoder and both proofs on success. Lean proves that these generic
equations accept exactly the assignments accepted by the [compiled circuit](Model.lean).
The copy matrix has its own index range. Each copy constraint requires the
selected witness bits to XOR to zero. The [transfer reader](Proofs/Transaction/Transfer.lean)
uses the certified witness locations. [Soundness](Proofs/Recovery/Soundness.lean)
and [completeness](Proofs/Recovery/Completeness.lean) establish the two directions.
[Tests/Circuit.lean](Tests/Circuit.lean) audits the underlying proofs independently
of the proof protocol.

To check **which circuit** this applies to, follow the shared
[compilation function](Circuit/Recovery.lean) into [checkedRecovery](Proofs/Recovery/Check.lean).
The checker constructs a [certificate](Proofs/Recovery/Certificate.lean) for
that exact in-memory layout, then compares the encoding with the on-disk kernel.

```sh
# From the repository root, with the public tables and kernel present
./check circuit
```

The [verification report](../docs/verification/circuit.md) gives the full reproduction
commands, digest and axiom audit. SigHash binding belongs to the transcript.
Formal correspondence with Rust remains outside these results.

</details>

<details>
<summary>Source map for contributors</summary>


| Directory | Responsibility |
|---|---|
| [Circuit](Circuit) | Build the [JoinSplit frames](Circuit/JoinSplit.lean), [compile](Circuit/Compile.lean) their invocations and [encode](Circuit/Export.lean) the layout. |
| [Proofs/Recovery](Proofs/Recovery) | Public theorems, certificate and executable checker. [Completeness](Proofs/Recovery/Completeness.lean) constructs a satisfying witness for each valid opening. |
| [Proofs/Transaction](Proofs/Transaction) | Extract keys, notes, membership paths and amounts. Connect both inputs and outputs to the public fields at the root. |
| [Proofs/Compiler](Proofs/Compiler) | Relate local gates, placement, packed copy ports and witness assembly to the R1CS model. |
| [Proofs/Hash](Proofs/Hash) | BLAKE2b, BLAKE3, Poseidon and Sinsemilla. |
| [Proofs/Curve](Proofs/Curve) | Pallas group laws, parameters, addition and fixed-base and variable-base multiplication. |
| [Proofs/Arithmetic](Proofs/Arithmetic) | Binary addition, canonical field values, reduction and residue arithmetic. |

For one example, follow [signed conservation](Proofs/Transaction/Balance/Conservation.lean)
through [the jsBalance frame](Proofs/Transaction/Balance/Frame.lean) and
[its actual wiring](Proofs/Transaction/Root/Wiring.lean) to
[`Tuned.conservation`](Proofs/Transaction/Root/Kernel.lean).

</details>
