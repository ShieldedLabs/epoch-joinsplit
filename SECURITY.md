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

The [typed RSM2 theorem](verification/Boundary/Typed.lean) assumes
separate random oracles for structured trials and Merkle compression.
A rule binds the public input using the history before the first inner
or bridge trial on its branch. An adversary can select a branch after
seeing all answers. The verifier supplies its public transcript,
including the states checked by replay. Merkle words are reconstructed
from the final hash log. Using this result alone leaves the transcript
encoding, challenge generation and separation of the oracles to review.

The [byte-level RSM2 theorem](verification/Boundary/EndToEnd.lean) starts with
arbitrary proof bytes and a 200-byte public input chosen by an adaptive
adversary. It covers the streaming Lean verifier with a certified circuit,
checked placement and fixed initial chaining value. In the random
compression model let `n = q + 2^20` for an adversary using at most `q`
calls. The probability of acceptance **and** failure to extract a transfer
opening that input is at most `n / 2^128 + 8 n (n + 1) / 2^256`. Public
setup is empty. The [operation inventory](docs/verification/rs-knowledge.md)
leaves solver costs and implementation overhead to human review.

The [privacy theorem](docs/verification/rs-rank.md) assumes a satisfying
assignment, covering placement, ideal challenge tape and ideal Merkle
oracles. It accounts for public rejection. The probability of an honest
abort remains open. Relating the default reduced rank test to the full
view requires a separate review. Privacy is independent of extraction.

Read [Review.lean](verification/Review.lean) for the precise review
boundary. Applying these results to Rust requires checking correspondence
of the verifier, allocation and seed, as well as the concrete hash and
randomness assumptions. The extra raw-compression privacy and completeness
definitions in [Security.Recovery](lean/Security/Recovery.lean) remain targets.

The fixture spending key and deterministic regression seed are public test
inputs. The example generates fresh proving randomness on each invocation.
