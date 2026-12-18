# Recovery JoinSplit circuit verification

[Circuit.lean](../../verification/Review/Circuit.lean) relates binary R1CS with
linear copy constraints to the JoinSplit specification. Section 4 selects
`circuits/recovery.iwk`. [`recovery_faithful`](../../verification/Review/Proof/Circuit.lean)
covers every successful read. [`loadSession_reads_circuit`](../../verification/Review/ProofSystem.lean)
proves that the session uses those exact matrices. [`solves_iff_satisfies`](../../verification/Review/Proof/Circuit.lean)
proves that the proof system and circuit agree on every witness, including
the public prefix and copy constraints.

**Soundness is proved for the certified spending-key circuit.**
[`Ironwood.Recovery.sound`](../../lean/Proofs/Recovery/Soundness.lean) takes
the [certificate](../../lean/Proofs/Recovery/Certificate.lean) for a compiled circuit,
200 public bytes and any witness satisfying the [R1CS](../../lean/Model.lean)
under [the public packing](../../lean/Circuit/PublicInput.lean). It proves that
`extract` returns a `Statement` and a private `Transfer` satisfying
[`RecoveryJoinSplit.opens`](../../lean/Spec/RecoveryJoinSplit.lean) with the fixed
[Orchard parameters](../../lean/Spec/Recovery/Orchard.lean). Encoding the statement
reproduces all 200 supplied bytes. For a known statement `s`, `valid_of_satisfies`
proves `RecoveryJoinSplit.valid Orchard.parameters s` from satisfaction on its
encoding. `packedSound` gives the same extraction guarantee when
copy equations are evaluated with [whole-word operations](../../lean/Proofs/Compiler/Wiring/PackedPorts.lean).
Neither theorem assumes honest witness generation or the improbability of
exceptional points.

**Completeness is proved for the same certified circuit.** For every valid opening,
[`openingComplete`](../../lean/Proofs/Recovery/Completeness.lean) gives one
packed assignment satisfying all of [`Instance.Satisfies`](../../lean/Model.lean).
Its public prefix matches the statement and decoding
recovers the original transfer. The same assignment handles the transaction
root, keys, four note frames and their callers, signed balance, both paths,
66 tree compressions and all twelve key and note expansions. The checker
binds [these constructors](../../lean/Proofs/Recovery/Opening.lean) to the
groups and root copy addresses used in extraction.

Run `./check fit` to check the [public placement](../../verification/Boundary/Fit.lean)
used by [the high-level verifier](../../verification/Review/ProofSystem.lean). It assigns live
private pairs in order to free slots, skipping reserved positions, then
places the pads and helpers. Lean checks that every referenced private pair
survives and that all occupied slots are distinct and allowed. This supplies
one placement for every opening. The Rust allocator is independent.

Both nullifier permutations use this assignment. Lean places their 128
Poseidon rounds, two parents and 180 external arithmetic children. It
proves the operand and return copies, including 97,920 round return bits,
and connects the keys, rho values and permutation outputs to the input
frames.

[ChildPlan.install](../../lean/Proofs/Recovery/Children.lean) places all nine
fixed-base multipliers with their window additions and field calls, both
variable-base multipliers with their signed splits, lookups and double-add
loops, and the 18 products and squares for the private points. Each batch
preserves the previous batches at their checked invocation addresses.
For each input, the [recipient proof](../../lean/Proofs/Curve/VariableBase/Recipient.lean)
checks all 765 bits of the base point and selected viewing key sent to the
variable-base multiplier, and all 510 bits of the diversified key returned
to the input frame. The [fixed-base return proof](../../lean/Proofs/Curve/FixedBase/Returns.lean)
connects all 510 result bits of each multiplication to the caller. It covers
one authorization point, two viewing-key blinders, four note blinders and
two nullifier products. The [blinding proof](../../lean/Proofs/Curve/FixedBase/Blinding.lean)
identifies the two operands and the full sum for each of the last eight
products. The [addition batch](../../lean/Proofs/Curve/FixedBase/BlindingBatch.lean)
places the additions, their 24 arithmetic children and their caller copies
on this same assignment. The [cached squares](../../lean/Proofs/Curve/FixedBase/BlindingSquares.lean)
supply the squared x coordinate of the first operand. Both viewing keys
share a single square, with one more for each note and nullifier.

The five Sinsemilla chains read the key and note messages from that same
assignment and agree with all 510 result bits per caller. The
[hash batch](../../lean/Proofs/Hash/Sinsemilla/Sequential/Batch.lean)
places five starts, 964 position lookups, 482 additions and 964 products.
The checker verifies that the 2,415 invocation addresses are active,
distinct and disjoint from the other writes. On that assignment Lean proves
the local gates and all 1,487,160 bit connections specified by the five
chains. This counts obligations, since copies can share physical lanes.

**Every gate equation holds.** The [coverage check](../../lean/Proofs/Compiler/Placement/Coverage.lean)
starts from the compiled circuit. It finds every active invocation in the
schedule by word base and invocation index. Disjoint word ranges make
the base unique among active groups. The [gate proof](../../lean/Proofs/Recovery/FrameGates.lean)
uses the final assignment for all 4,528 invocations. Checked packet
placement [lifts these local proofs](../../lean/Proofs/Compiler/Gates.lean)
to all packets, including padding.

**Every copy equation holds.** The [wiring proofs](../../lean/Proofs/Recovery/CopySweep.lean)
mark the physical lanes whose parity they prove zero. They include
the [variable-base loop and field calls](../../lean/Proofs/Curve/VariableBase/CopyLanes.lean).
A repeated connection sets the same bit again. The [coverage proof](../../lean/Proofs/Compiler/Wiring/Sweep.lean)
requires every unmarked lane in the 70,578 stored ports to have an empty
bit form. Ports beyond the stored array evaluate to zero by construction.
The [circuit review](../../lean/Tests/Circuit.lean) states both directions
without mentioning a frame schedule or copy index.

## Artifact and scope

The [exporter](../../lean/ExportRecovery.lean) and [checker](../../lean/Proofs/Recovery/Check.lean)
share [one compilation function](../../lean/Circuit/Recovery.lean) that runs
`JoinSplit.recovery` → `reachable lib root #[]` →
`Compile.kernel defs (batchPorts := true)`. The checker generates the
circuit in memory, [certifies its layout](../../lean/Proofs/Recovery/Check/Hashes.lean)
and compares the encoded bytes with `circuits/recovery.iwk`.
The theorem is quantified over certified circuits. Instantiation on this
particular layout uses a successful run of `checkedRecovery`. The executable
also checks the Recovery dimensions through `checkedDimensions`. Its result contains
both inputs to the [binary circuit connection](../../verification/Boundary/Circuit.lean)
for the same layout. Lean does
not prove that the IO program always succeeds. The [BLAKE3 pin](../../fixtures/recovery/kernel.blake3) is
`c14b9282f54219f0759506bb2b2a5d85c76fff6724852d51a7ef7aa58d4a0129`.

| Quantity | Checked or measured value |
|---|---:|
| Certified IWK1 export | 388,153,110 bytes |
| Rust deployment image | 17,363,678 bytes |
| Groups | 139 |
| Active frame invocations | 4,528 |
| Batched copy ports | 70,578 |
| Used word extent / capacity | 2,068,480 / 2,097,152 |
| Used packet extent / capacity | 2,039,808 / 2,097,152 |
| Packed private / public 128-bit elements | 981,904 / 13 |
| Packed witness | 981,917 elements, 15,710,672 bytes |
| Padded witness domain | 16 MiB |

The [Recovery allocation](../protocol/recovery.md#packing) leaves 49,478 elements
free after the private values, pads, bridge helpers, reserved prefix and
additional masks. These counts describe this layout. They do not establish
a minimum, peak prover memory or proof size.

The [residue builder](../../lean/Circuit/PastaResidues.lean) processes the
first triple in each column before moving to the next triple. Carries enter
the next layer. The [certificate generator](../../lean/Proofs/Arithmetic/Residues/Leaf/Accumulator.lean)
replays the same schedule. The checker independently validates the physical
gate identities and their weighted sum coefficient by coefficient.

For evaluation, [`Batched.holds_iff`](../../lean/Proofs/Recovery/Batched.lean)
proves that reordering the pins of each linear form and batching consecutive
frame invocations preserves satisfaction. Each pin list must be a permutation
of the original, including repeated pins, and the batch widths must add up to
the group's invocation count. `Batched.sound` then applies the existing
Recovery extraction theorem. `Batched.tiled_sound` instantiates the theorem
with pins grouped by source word and the greedy 8, 4, 2, 1 dispatch. It
proves batch coverage for any division of the group into consecutive tiles
whose lengths sum to the invocation count. These results concern the Lean model.
Rust regression tests compare the optimized evaluation with the original
matrices. The theorem does not verify the Rust implementation.

The [specification](../../lean/Spec/RecoveryJoinSplit.lean) uses complete point
addition to compute values in `transferRules`. The full predicate `opens`
also requires `Sequential.defined`, the two checks per Sinsemilla digit
from the [Orchard recovery frontend](https://github.com/zcash/orchard/blob/b1914ed266ba738fe560aa1ad8272015daef4d0f/src/circuit/recovery.rs#L39-L77)
and its [pinned gadget](https://github.com/zcash/halo2/blob/687299c0d0002c7cc9521eb68eef061ad8ff9f05/halo2_gadgets/src/ecc/chip/complete_curve.rs#L233-L395).
[Hinoki](https://github.com/zcash/halo2/pull/1021) supplies the upstream proving
backend. The comparison covers these circuit rules at the stated revisions.
It makes no claim about consensus adoption or formal equivalence to upstream Rust.

The circuit covers one spending key, both viewing-key scopes, two inputs
and two outputs. Each output uses its corresponding input nullifier as rho.
The recovery tree has 32 levels with [level-specific internal contexts](https://github.com/zcash/orchard/blob/b1914ed266ba738fe560aa1ad8272015daef4d0f/src/circuit/recovery/tree.rs#L92-L109).
SigHash is copied as public data. Transcript binding, anchor recognition,
duplicate nullifier rejection, qsk and note encryption are separate.
Extracting witness values from an accepting protocol transcript and proving
zero knowledge are outside this theorem.

## Dependency map

The [copy index](../../lean/Proofs/Recovery/Check/Copies.lean) locates candidate
lanes. A candidate only counts once its physical equation is checked.
[FieldFrames](../../lean/Proofs/Recovery/Check/FieldFrames.lean) returns contracts
for multiplication, squaring, the MDS map and the fused partial round.
[Layout](../../lean/Proofs/Recovery/Check/Layout.lean) connects those checks to the
frame invocations used by the transaction. The [root certificate](../../lean/Proofs/Transaction/Root/Kernel.lean)
records the facts needed for extraction. The [reverse construction](../../lean/Proofs/Transaction/Assembly/Root.lean)
is separate and conditional on a joint opening witness.

| Obligation | Evidence to check on that layout |
|---|---|
| Public input | [Codec](../../lean/Proofs/Transaction/Public/StatementCodec.lean) and [public packing](../../lean/Proofs/Transaction/Public/Packing.lean) connect 200 bytes to the unit and 25 words. Four canonical coordinates come from the producers. |
| Conservation | [Adder](../../lean/Proofs/Arithmetic/Binary/PackedAdder.lean) → [balance frame](../../lean/Proofs/Transaction/Balance/Frame.lean) → [root flows](../../lean/Proofs/Transaction/Root/Wiring.lean). In reverse, [balance construction](../../lean/Proofs/Transaction/Balance/Witness.lean) → [placement](../../lean/Proofs/Transaction/Assembly/Placement.lean) → [root copy checks](../../lean/Proofs/Transaction/Root/CopiesExport.lean). |
| Paths | [Aligned compression](../../lean/Proofs/Hash/Blake3/Aligned.lean), domain constants, swaps, guard and physical copies → [membership](../../lean/Proofs/Transaction/Membership/Correctness.lean). Only zero amounts bypass membership. |
| Keys and notes | Personalized BLAKE2b, reductions, canonical point checks, scope selection, fixed windows, positional hashes and four-way variable multiplication → [key](../../lean/Proofs/Transaction/Keys/Export.lean), [input](../../lean/Proofs/Transaction/Inputs/Result.lean) and [output](../../lean/Proofs/Transaction/Outputs/Commitment.lean) contracts. |
| Field operations | [Residue identity](../../lean/Proofs/Arithmetic/Residues/Identity.lean) and full schedules bind reduced products and squares, including the inline chord square. The linear map and fused power rounds must agree with the [Poseidon schedule](../../lean/Proofs/Hash/Poseidon/Schedule.lean) and the exact operand and return lanes. |
| Extraction | [TransferProof.correct](../../lean/Proofs/Transaction/Transfer.lean) combines these contracts with publication, paths and balance. [Export checks](../../lean/Proofs/Transaction/TransferExport.lean) supply the two sides. |
| Hash domains | [`Tuned.guarded`](../../lean/Proofs/Transaction/Root/HashDomains.lean) carries the five domain checks onto the extracted opening. [`sequential_iff`](../../lean/Proofs/Hash/Sinsemilla/DomainEquivalence.lean) ties their preimages to the specification. |

The layout checks cover placement, bounds, cyclic, negacyclic and low
residues, late squares, MDS maps,
fused power rounds, four fixed-base tables and two variable-base products.
The two GLV multipliers each use 65 signed digits. The
[split existence proof](../../lean/Proofs/Curve/VariableBase/Split/ShortSplit.lean) is independent
of the Rust decomposition algorithm.

## Sequential hash and exceptional points

For sequential accumulator A, selected generator S and k remaining digits,
the [builder](../../lean/Circuit/JoinSplit/Group.lean) uses P = [2^(k+1)]A and
T = [2^k]S. Two adjacent tables select T and 2T with the same ten bits.
The circuit requires finite P, x(P) ≠ x(2T), and matching low y bits when
x(P) = x(T). For P = T it returns 2T. P = −T and P = ±2T are rejected.
The separate addition of commitment randomness uses complete addition.

* [`allowed_iff`](../../lean/Proofs/Hash/Sinsemilla/Positional/Double.lean) proves exactly
  the two distinct-x conditions of (A + S) + A. [`stepExact`](../../lean/Proofs/Hash/Sinsemilla/Sequential/Step.lean)
  and [`hashExact`](../../lean/Proofs/Hash/Sinsemilla/Sequential/Hash.lean) prove the field
  equations in both directions. Lean checks all 1,024 first digits in both
  domains. [`opening_iff`](../../lean/Proofs/Hash/Sinsemilla/Sequential/Transfer.lean)
  applies the equivalence to all five preimages.
* [Table certificates](../../lean/Proofs/Hash/Sinsemilla/Sequential/Tables.lean) cover
  109 position tables and both starts. [One wiring description](../../lean/Proofs/Hash/Sinsemilla/Sequential/Wiring.lean)
  specifies the digits, padding, accumulator inputs, product calls and result
  spans of one 51-digit key hash and four 109-digit note hashes.
  [Extraction](../../lean/Proofs/Hash/Sinsemilla/Sequential/Soundness.lean)
  reads these connections from a satisfying assignment. All 482
  post-start additions use [`frameSound`](../../lean/Proofs/Hash/Sinsemilla/Sequential/Frame.lean)
  with two multiplications and one inline square each.
* [`frameComplete`](../../lean/Proofs/Hash/Sinsemilla/Sequential/Witness.lean) constructs
  the arithmetic inputs, gates and child connections.
  [`hashComplete`](../../lean/Proofs/Hash/Sinsemilla/Sequential/Construction.lean) joins
  them into a full local hash chain. [`transferHashesComplete`](../../lean/Proofs/Recovery/Completeness.lean)
  ties every chain to the key and note frames of the decoded transfer.
  [Batch.gates](../../lean/Proofs/Hash/Sinsemilla/Sequential/Batch.lean)
  transfers the local constraints to their packed invocation addresses.
  [Batch.place](../../lean/Proofs/Hash/Sinsemilla/Sequential/Wiring.lean) proves
  that the same connections have zero parity on this witness.

## Deployment image

The [Rust packer](../../src/r1cs/circuit/kernel/packed.rs) reads the copy
ports directly from the pinned IWK1 export. For each referenced word it
finds the owning frame and the word's offset in that frame. A new batch
starts when the first word of a port belongs to a frame the current batch
has not yet used. Numbering the frames in order of first use lets batches
share a program even when their frame addresses differ.

The 70,578 ports use 3,931 batches and 567 distinct programs containing
16,105 instructions. Before discarding the original ports, the packer
resolves every instruction and compares its constant mask, ordered words
and bit ranges with the export. The Lean checker establishes the export's
link to the call graph. Rust checks the encoding of that export.

The deployment image stores the programs and each batch's frame bases.
The loader builds the column index directly from them. Both the index and
the cache of resolved whole words stay out of the image.

Independent Zstandard frames allow parallel decoding of the wiring and chip
data. The offline packer uses level 11. The loader checks the image pin
before reading lengths and limits each decoded block to 32 MiB.
A chip template contains the frame metadata, A and C programs and witness
instructions. Each chip names a template and supplies its B program. The
139 definitions use 27 templates. For example, the 109 Sinsemilla table
positions share a 6,529-byte template. Their B programs take 7,626,978 bytes
in total. The loader shares the entire immutable frame program as well as
the A and C programs across chips that use one template.

The forward evaluator and the Frobenius transpose read the same matrix
instructions. A sparse term normally fits in one 32-bit word. The low 18
bits encode the input word and the rotation, source bit or output lane.
The remaining 14 bits select a mask from a dictionary shared across packets.
A new dictionary can start between packets. If either operand is too large,
an all-ones escape word precedes the two full-width operands. Dense blocks
store all 64 column masks directly.

The IWK1 reader checks each affine instruction against consecutive gates
in B. Every gate must contain the original inputs in order followed by the
corresponding output pin. Inputs must precede the entire output range. A
match lets the instruction store just the first gate, output pin and bit count.
Otherwise the writer keeps the original forms and evaluates them in order.

All 241 affine instructions in Recovery match. For each, the witness writer
evaluates the relevant packets of B and XORs out the current output bits.
It uses the same coefficients as the prover. Matrix sides with noncanonical
pin order retain a lossless representation for the reference evaluator.

The [image pin](../../fixtures/recovery/packed.blake3) authenticates the exact
Rust encoding before decoding. The image embeds the IWK1 digest, which remains
the transcript identity. A digest identifies bytes. Correspondence between
those bytes and the Lean export relies on the packer and loader. The
`packed_matches_export` test regenerates the file, compares all matrix
entries, witness programs, copy ports and fixture witness values, and checks
rejection of altered files. The deterministic proof test loads the image.
Changes to the encoding require review of the image pin.

## Reproduction

Run from the root with Lean 4.36.0 and Rust 1.97.1. The root Lake package
uses mathlib and builds independently of Drift.

Generate the tables and kernel once with `./check prepare`. Run
`./check circuit` to check the tracked fixtures in isolation, build all circuit
proofs and compare the full kernel to the certified compilation.
`./check proofs` includes the [circuit axiom audit](../../verification/AuditCircuit.lean).
It rejects dependencies outside Lean's standard three axioms.

Run `./check integration` to include the large fixture. The
[Rust fixture audit](../../tests/recovery.rs) checks the digest, dense satisfaction,
all packed values, the RS proof and rejection of changed anchor
and SigHash values. This is runtime evidence on one fixture. The artifact
serializer, Rust loader and Rust witness generator have no formal correspondence
proof here.
