# Verification boundary

This is research software. Do not use it to protect funds or private
transaction data.

## Circuit soundness

The [transaction relation](lean/Spec/RecoveryJoinSplit.lean) describes the
public statement and what counts as a valid opening. Given a certificate and
a satisfying assignment, [the theorem](lean/Proofs/Recovery/Soundness.lean)
extracts such an opening. The [checker](lean/Proofs/Recovery/Check.lean)
certifies a concrete layout and compares its encoding with the local circuit
file. The Rust code checks the [pinned digest](fixtures/recovery/kernel.blake3).

The five local Sinsemilla computations have [completeness proofs](lean/Proofs/Recovery/Completeness.lean).
Constructing a single satisfying packed witness for every valid opening
remains open. The loader, serializer, allocator and witness generator are
outside the circuit theorem.

## Proof system

The [inner theorem](docs/verification/inner.md) fixes the statement and
assignment before the adversary runs. It charges errors to distinct trials
in an ideal tagged experiment. A verifier accepting a serialized proof does
not by itself supply the fixed assignment required by that theorem.

The [RS outer protocol](docs/protocol/rs.md) uses additional out-of-domain
evaluations at the last stage. Its cost calculations and execution tests
do not prove knowledge extraction, zero knowledge or their composition
with the inner theorem. The [Lean security definitions](lean/Security)
describe targets. They are not release guarantees.

The fixture spending key and deterministic regression seed are public test
inputs. The example generates fresh proving randomness on each invocation.
