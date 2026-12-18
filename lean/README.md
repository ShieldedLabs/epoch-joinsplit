# Reviewing Recovery JoinSplit

For a security review, follow [the review guide](../SECURITY.md) and read
section 1 below for the transaction relation. You can stop before section 2.

To understand how a satisfying circuit witness gives a valid transaction,
continue to [the R1CS definition](Model.lean) and
[the circuit soundness theorem](Proofs/Recovery/Soundness.lean).

## 1. What counts as a valid transaction?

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

## 2. What counts as a satisfying R1CS witness?

Read through `Instance.Satisfies` in [Model.lean](Model.lean). A witness assigns
64-bit words. Its public prefix must match, every bit lane must satisfy
`(A W) AND (B W) = C W`, and every copy parity must be zero. Each linear form
uses XOR. [PublicInput.lean](Circuit/PublicInput.lean) packs the constant one
followed by 25 little-endian words from the 200 bytes.

The rest of Model.lean defines `ChipCircuit.toInstance`. It gives the exact
matrices and copy constraints denoted by the compact circuit description.

## 3. What does the theorem guarantee?

For a certified circuit `C`, [`transferOfWitness_opens`](Proofs/Recovery/Soundness.lean)
proves the following implication for **every** statement `s` and R1CS witness `W`.

```lean
C.toInstance.Satisfies (Public.packFor cert.publicSize s.encode) W →
  RecoveryJoinSplit.opens Orchard.parameters s (transferOfWitness cert W)
```

The [transfer reader](Proofs/Transaction/Transfer.lean) reads the spending key,
both input notes and paths, and both output openings from the certified frame
locations in `W`. It needs no statement or honest witness generator.
`valid_of_satisfies` follows by using this transfer as the existential witness.

For an arbitrary 200-byte input, `Ironwood.Recovery.sound` also proves that
decoding succeeds and re-encoding the recovered statement gives those exact
bytes. [The circuit review](../review/Circuit.lean) checks the implication
against the concrete reader and audits the axioms independently of the proof
protocol.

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
[Completeness](Proofs/Recovery/Completeness.lean) gives the converse. Every
valid opening yields a satisfying assignment that decodes to the same transfer.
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
