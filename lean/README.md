# From a circuit witness to a JoinSplit transfer

For the same 200 public bytes, does every satisfying assignment decode to a
valid transfer? Can every valid transfer be represented? Read the two predicates
and the bridge below. Each Lean excerpt links to its source.

## 1. Binary R1CS

The first `p` witness bits must match the public input. For each constraint,
XOR the bits selected by each list (`^^`), then check that the AND (`&&`) of
the first two results equals the third.

[R1CS and satisfaction](../verification/Review/R1CS.lean#L4-L17)

```lean
structure R1CS (p : Nat) where
  witnessBits : Nat
  publicFits : p ≤ witnessBits
  constraints : Nat
  -- Each list selects the witness bits to XOR in one linear form.
  (a b c : Fin constraints → List (Fin witnessBits))

abbrev R1CS.Witness {p : Nat} (k : R1CS p) :=
  Fin k.witnessBits → Bool

def R1CS.Satisfies {p : Nat} (k : R1CS p) (x : Fin p → Bool) (w : k.Witness) : Prop :=
  let dot := fun indices => List.foldr (fun j b => w j ^^ b) false indices
  (∀ j : Fin p, w (j.castLE k.publicFits) = x j) ∧
  (∀ i, (dot (k.a i) && dot (k.b i)) = dot (k.c i))
```

## 2. JoinSplit specification

A private [transfer](Spec/RecoveryJoinSplit.lean#L38-L57) opens the supplied
bytes if its [public statement](Spec/RecoveryJoinSplit.lean#L59-L69) encodes
to exactly those bytes and the transfer satisfies the rules below.

[Public bytes and the opening predicate](Security/Opening.lean#L9-L12)

```lean
abbrev Public := HashBased.Bytes 200

def Opens (x : Public) (w : Transfer) :=
  ∃ s : Statement, s.encode = x ∧ opens Orchard.parameters s w
```

[Transaction relation](Spec/RecoveryJoinSplit.lean#L159-L160)

```lean
def opens (p : Parameters) (s : Statement) (t : Transfer) : Prop :=
  transferRules p s t ∧ Sequential.defined p s t
```

- [transferRules](Spec/RecoveryJoinSplit.lean#L105-L114) checks key validity,
  signed balance, input membership for nonzero notes, nullifiers and output
  commitments.
- [Sequential.defined](Spec/RecoveryJoinSplit.lean#L144-L153) checks that
  the key hash and all four note hashes are defined.

Follow [Orchard parameters](Spec/Recovery/Orchard.lean#L1176),
[primitives](Spec/Recovery/Primitives.lean), [BLAKE2b](Spec/Recovery/Blake2b.lean),
[BLAKE3](Spec/Blake3.lean) and [byte conventions](Spec/Bytes.lean) for the details.

## 3. Witness bridge

[loadCircuit](../verification/Review/Proof/Circuit.lean#L142) returns a checked
key and one decoder. Its public input begins with the 64-bit integer one,
followed by the 200 statement bytes, low bit first.

[Public packing and both guarantees](../verification/Review/Circuit.lean#L9-L21)

```lean
def publicInput (x : Public) (j : Fin (64 + 200 * 8)) : Bool :=
  if j.val < 64 then decide (j.val = 0)
  else
    let i := j.val - 64
    (x[i / 8]'(by omega)).toBitVec.getLsbD (i % 8)

structure CheckedCircuit where
  key : R1CS (64 + 200 * 8)
  decode : key.Witness → Transfer
  -- Every satisfying witness opens the same public statement.
  sound : ∀ x w, key.Satisfies (publicInput x) w → Opens x (decode w)
  -- Every valid transfer has a witness that decodes back to that transfer.
  complete : ∀ x t, Opens x t → ∃ w, key.Satisfies (publicInput x) w ∧ decode w = t
```

[Soundness](../verification/Review/Proof/Circuit.lean#L115) applies to **any**
satisfying assignment. The decoder receives only the assignment.
[Completeness](../verification/Review/Proof/Circuit.lean#L123) requires
the decoded transfer to be **the original transfer**. Multiple assignments
can encode it.

Run `./check security` for the full dependency reader in `target/circuit.md`
or the [offline HTML reader](../verification/README.md#circuit).
Run `./check review` to check the concrete circuit and parameter files.
The [security boundary](../SECURITY.md) explains what remains outside the
circuit theorem, including the compiled verifier.

<details>
<summary>How the compiled circuit is checked</summary>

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
