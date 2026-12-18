# Which parts of Drift does Recovery use?

The [root package](../../lakefile.toml) checks the transaction specification,
circuit and opening relation independently. Only the [verification package](../../verification/lakefile.toml)
depends on Drift. [AuditCircuit](../../verification/AuditCircuit.lean) checks
the compiled imports of the circuit and security specification together.
The root package can build with no Drift checkout.

## Reading the statement

Run `./check security`. The reader begins with the type of
[`Review.loadVerifier`](../../verification/Review/System.lean).
[AuditReview](../../verification/AuditReview.lean) follows its definitions and
constructors, including inferred arguments. [The reader generator](../../tools/knowledge.py)
checks that every Drift dependency is in a permitted interface. The set can
shrink. Adding an unrelated module to Drift requires no consumer edit.

| Review question | Drift modules |
| --- | --- |
| Which oracle is sampled and when? | `Core.Oracle`, `Oracle.Join`, `FiatShamir.Compression` |
| How are extracted bits, bytes and addresses interpreted? | `Data.Bits`, `Data.Bytes`, `Binary.Index`, `Binary.Address` |
| Which equations update the public claims? | `Binary.Tables`, `Sumcheck.Round`, `Sumcheck.Constraints`, `Sumcheck.Switch`, `Folding.Claims`, `Folding.Projection` |

These are module boundaries. The reader includes only the source ranges it
actually reaches. The application owns the key, field instantiation, parameter
choices, query routing, privacy construction, verifier and numerical bounds.

## Checking the proofs

Run `./check proofs`. [AuditDependencies](../../verification/AuditDependencies.lean)
follows the compiled proof terms and loader bodies as well. It writes a sorted
list of Drift modules for each root.

| File under `target/` | Question |
| --- | --- |
| `Review.loadVerifier-drift.txt` | What verifies the returned system on the typed oracle? |
| `Ironwood.Boundary.Compression.knowledge-drift.txt` | What verifies extraction in the compression experiment? |
| `Ironwood.Boundary.privacy-drift.txt` | What proves the separate ideal-leaf privacy comparison? |

The last experiment has a [local simulator](../../verification/Privacy/Ideal/Oracle.lean)
with programmable answers. The audit checks that only the last root uses
that experiment. Shared finite draws and tree paths come from Drift.

## Source ownership

The following groups moved out of the verification package. Imports begin
with `Drift.`. Each domain keeps supporting proofs in its `Proofs` directory.

| Former source | Reusable domain |
| --- | --- |
| `Ironwood.Table`, `Ironwood.Accounting`, `Outer.Join`, `Outer.Rename`, generic permutations in `Outer.Routes` | `Oracle` |
| `Coding.Index`, `Commitment.Address`, `Commitment.Projection` | `Binary` and `Folding` |
| `Coding.Decode` matrix, tree, rational interpolation and reader | `Decoding` |
| `Verifier.Frontier` | `Merkle` |
| `Review.Rank` | `Probability` |
| Little-endian packing in `Review.Payload` and bounded reads in `Verifier.Recovery` | `Data` |

The application and the protocol can each state how bytes are interpreted.
[Output](../../verification/Review/Proof/Output.lean) proves that decoding
extracted bits gives the transfer certified by the independent circuit.
