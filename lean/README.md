# Reviewing Recovery JoinSplit

Run `./check security` from the repository root. Open `target/circuit.md`
or the [offline HTML reader](../verification/README.md#circuit). Both show
the definitions reached from the checked result, followed by the parameter
tables. Lean checks the proof bodies.

## 1. Which assignments satisfy the R1CS?

Read [R1CS.Satisfies](../verification/Review/R1CS.lean). The first `p` bits of
the witness must equal the public input. The three matrices contain lists of
bit indices. XOR the selected bits in each linear form, then check
`(A w) AND (B w) = C w` for every constraint. This definition is independent
of the application, circuit layout and proof system.

## 2. Which transfers open the public bytes?

Start with [Security.Opens](Security/Opening.lean). The statement has to
encode to exactly the supplied 200 bytes. Then check the transaction rules
and the domain of the five hashes.

In [RecoveryJoinSplit.lean](Spec/RecoveryJoinSplit.lean), read `Statement`,
`Transfer`, `Statement.encode` and `opens`.

* The **public statement** contains the anchor, two nullifiers, two commitment
  coordinates, signed net amount and SigHash. Its encoding is exactly 200 bytes.
* The **private witness** is a `Transfer`. It contains the spending key, two input
  notes with positions and authentication paths, and two output openings.
* `opens p s t` requires both the transaction rules and the definedness of all
  five sequential Sinsemilla hashes. `valid p s` means there exists such a
  transfer. The theorem fixes `p` to [Orchard.parameters](Spec/Recovery/Orchard.lean).

For the underlying math, follow [Primitives](Spec/Recovery/Primitives.lean),
[BLAKE2b](Spec/Recovery/Blake2b.lean), [BLAKE3](Spec/Blake3.lean) and
[byte conventions](Spec/Bytes.lean). The spec imports no circuit or proof code.

## 3. Does the bridge preserve each witness?

Read [publicInput and CheckedCircuit](../verification/Review/Circuit.lean).
The public prefix consists of a 64-bit one and the 200 bytes, low bit first.
For a single key and a single decoder, check both directions.

- **Soundness** starts with any satisfying assignment. Decoding that
  assignment gives a transfer that opens the same public bytes.
- **Completeness** starts with any valid transfer. Some satisfying assignment
  decodes back to that very transfer. Different assignments may decode to it.

That completes the mathematical review. The [security boundary](../SECURITY.md)
separates the circuit claim from acceptance of a serialized proof.

## Checking the concrete circuit

[loadCircuit](../verification/Review/Proof/Circuit.lean) returns the checked
matrices, decoder and both proofs on success. Lean proves that these generic
equations accept exactly the assignments accepted by the [compiled circuit](Model.lean).
For each linear copy constraint, the first two forms are empty and the third
is the copy parity. The [transfer reader](Proofs/Transaction/Transfer.lean)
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

## Where to change or investigate something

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
