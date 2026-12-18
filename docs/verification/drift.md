# Which parts of Drift does Recovery use?

The [root package](../../lakefile.toml) checks the transaction specification,
circuit and opening relation independently. Only the [verification package](../../verification/lakefile.toml)
depends on [Drift](https://github.com/ShieldedLabs/drift). [AuditCircuit](../../verification/AuditCircuit.lean) checks
the compiled imports of the circuit and security specification together.
The root package can build with no Drift checkout.

## Reading the statement

Run `./check security`. The [RSM4 reader](rank-free.md) follows the result of
[`Recovery.loadSession`](../../verification/Review/RSM4/Load.lean). It checks
that the three guarantees and checked session data together reach exactly
the definitions in that result. A separate reader covers the component experiments.
The guarded RSM3 reader starts at [`Review.loadVerifier`](../../verification/Review/System.lean).
[AuditReview](../../verification/AuditReview.lean) follows definitions and
constructors, including inferred arguments. For the guarded verifier,
[the reader generator](../../tools/knowledge.py) also checks that each Drift
dependency is in a permitted interface. Adding an unrelated module to
Drift requires no consumer edit.

| Review question | Drift modules |
| --- | --- |
| Which oracle is sampled and when? | `Core.Oracle`, `Oracle.Join`, `FiatShamir.Compression` |
| How are extracted bits, bytes and addresses interpreted? | `Data.Bits`, `Data.Bytes`, `Binary.Index`, `Binary.Address` |
| Which equations update the public claims? | `Binary.Tables`, `Binary.Functional`, `Sumcheck.Round`, `LaneSkip.Interpolation`, `Frobenius.Switch`, `Folding.Claims`, `Folding.Projection` |

These are module boundaries. The reader includes only the source ranges it
actually reaches. The application owns the key, field instantiation, parameter
choices, query routing, privacy construction, verifier and numerical bounds.

## Where the constraints enter

The circuit lives in the root package. The [binary reduction](../../verification/Ironwood/BinaryR1CS/Protocol.lean)
interprets the four matrices as gates and copy checks. It supplies the tables
for the 64-lane skip and sumcheck. [ToPacked](../../verification/Ironwood/BinaryR1CS/ToPacked.lean)
then applies the independent Frobenius switch to the resulting bit claim.
[AuditInner](../../verification/AuditInner.lean) checks the local reduction
proofs. The concrete Recovery challenges live in [Inner](../../verification/Ironwood/Inner/).

## Checking the proofs

Run `./check proofs`. [AuditDependencies](../../verification/AuditDependencies.lean)
follows the compiled proof terms and loader bodies as well. It writes a sorted
list of Drift modules for each root.

| File under `target/` | Question |
| --- | --- |
| `Review.loadVerifier-drift.txt` | What verifies the returned system on the typed oracle? |
| `Ironwood.Boundary.Compression.knowledge-drift.txt` | What verifies extraction in the compression experiment? |
| `Ironwood.Boundary.privacy-drift.txt` | What proves the separate ideal-leaf privacy comparison? |

The [RSM4 results](rank-free.md) have separate inventories.

| File under `target/` | Question |
| --- | --- |
| `Review.RSM4.Recovery.load-drift.txt` | What proves RSM4 extraction to the original opening predicate? |
| `Review.RSM4.Recovery.loadSession-drift.txt` | Which proofs support all three guarantees on the checked circuit? |
| `Review.RSM4.privacy-drift.txt` | What proves RSM4 simulation for a single independent attempt? |
| `Review.RSM4.Transcript.adaptive-drift.txt` | What proves the released-transcript comparison with shared compression? |
| `Review.RSM4.Recovery.observerBound-drift.txt` | What changes when the full sender uses independent structured challenges? |
| `Review.RSM4.Recovery.prefixBound-drift.txt` | How do the inner and bridge simulations affect the full sender comparison? |
| `Review.RSM4.Recovery.zeroKnowledge-drift.txt` | What proves statistical zero knowledge for the full typed sender, including refusals? |

The two ideal-leaf privacy experiments use a [local simulator](../../verification/Privacy/Ideal/Oracle.lean)
with programmable answers. The audit checks that all remaining roots are
independent of that simulator. Shared finite draws and tree paths come from Drift.

## Shared data conventions

Drift supplies the bit and byte operations used by the verifier. The
[transaction specification](../../lean/Spec/Bytes.lean) defines its own
encoding independently. [Output](../../verification/Review/Proof/Output.lean)
proves that decoding the extracted bits gives the transfer certified by
the circuit.
