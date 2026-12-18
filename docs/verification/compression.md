# Recovery JoinSplit with one ideal compression function

[Compression.knowledge](../../verification/Boundary/Compression.lean) proves
knowledge soundness for the **Lean byte verifier**. The
[Rust bound](../../verification/Rust/Prepared.lean) covers successful calls
to the **translated verifier driver** with a key from the translated
constructor. The remaining hypotheses concern circuit preparation,
dimensions and the deterministic pairing computed by the circuit evaluator.

## Read the claim first

1. In the [experiment](../../lean/Security/Experiment.lean), the attacker
   and verifier share a single random table. A key contains the 256-bit
   chaining value, 512-bit block, 64-bit counter, 32-bit length and 32-bit
   flags. Every key is legal. Each new key returns 512 independent uniform
   bits. Repeating a key returns its original answer.
2. Fix a certified circuit, layout and public domain digest. The attacker
   makes at most `q` adaptive compression calls and chooses **both** the 200
   public bytes and arbitrary proof bytes. The verifier has a separate
   allowance of `2^20` calls and rejects proofs longer than 83,576 bytes.
3. With `N = q + 2^20`, the [joint probability](../../lean/Security/Verifier.lean)
   of acceptance and failed extraction is at most
   `N / 2^128 + 8 N (N + 1) / 2^256`. The extractor gets the submission and
   the ordered history of first queries and answers, including verification.
   It cannot query the table. There is no running-time bound here.
4. Read `extracts_iff` alongside [Opens](../../lean/Security/Opening.lean).
   Success requires a decoded statement which encodes back to those very
   bytes, and a private transfer satisfying
   [RecoveryJoinSplit.opens](../../lean/Spec/RecoveryJoinSplit.lean) for that
   statement. The result says nothing about honest acceptance or privacy.

## Where the typed proof fits

The [parser](../../verification/Ironwood/Verifier/Recovery.lean) passes the
frame and remaining proof bytes to the [entry and inner rounds](../../verification/Boundary/Compression/Front.lean),
[bridge](../../verification/Boundary/Compression/BridgeGame.lean) and
[three RS stages](../../verification/Boundary/Compression/OuterPipe.lean).
The simulation uses the [typed proof](knowledge.md) internally. The
attacker never has to supply round identifiers or respect this structure.

Two details prevent a simple substitution of hash outputs for typed coins.

* An attacker can ask about a later counter before counter zero or before
  the statement is known. The [statement argument](../../verification/Boundary/Compression/Statement.lean)
  uses the earlier log prefix and the absorbed header to recover which
  statement the trial concerns. The [simulation](../../verification/Boundary/Compression/OuterSimulation.lean)
  accounts for exceptional histories in the bound.
* A position trial can consume duplicates or exhaust its 64 candidates.
  The [sampler](../../verification/Ironwood/Verifier/Query.lean) relates
  success to sampling without replacement. The [counter proof](../../verification/Ironwood/Verifier/Prefix.lean)
  preserves the exact prefix read. Treating unused counters as public calls
  would change the extractor's input.

The extractor replays the proof using the completed history to find the
three exits and the public basis scalar. The [backward decoder](../../verification/Boundary/Compression/Recovery.lean)
uses the scalar to undo the two basis changes and recovers the transfer
using the fixed private addresses. The first query fixes the scalar before
the entry challenges, even for a malicious prover.

## What reaches production Rust

The [transfer theorem](../../verification/Boundary/Compression/Implementation.lean)
reduces correspondence to a deterministic check on each fixed table.
Every successful execution must give Lean acceptance and the same ordered
first-answer history, starting with any consistent adversary history.
Rejected executions cannot cause the joint failure event.

[Verification.lean](../../verification/Rust/Verification.lean) defines
acceptance by calling the translated `public_words` and
`Key::verify_with_oracle`. The latter returns the supplied oracle after
the last check. The ordinary Rust caller discards the stateless BLAKE3
oracle. In the experiment, its state records the queries. The proof
derives the successful subcalls and the last oracle from that return
value, including propagation of errors and the final equality.

The Rust driver is generic over compression and a deterministic
[`CircuitEvaluation`](../../src/composition/bridge.rs). The public
`RecoveryKey` fixes the latter to `CircuitLayout` by a type alias.
The implementation uses static dispatch. The audit translates the
generic driver and prints the exact mathematical obligation for the
circuit implementation. It does not yet prove the implementation
that calls `frobenius::evaluate::contract`.

[Prepared.lean](../../verification/Rust/Prepared.lean) starts with a
compiled instance whose mask schedule and auxiliary addresses came from
the translated Rust constructors. It proves that
`Key::new` builds the outer key from
that schedule and copies the circuit, layout and domain unchanged.
[FreeSlots.lean](../../verification/Rust/FreeSlots.lean) and
[Extras.lean](../../verification/Rust/Extras.lean) prove address bounds for
every occupancy bitmap on which allocation succeeds. [Addresses.lean](../../verification/Rust/Addresses.lean)
decodes those addresses into one Lean layout for all adversaries. The
private circuit addresses are a separate input to the pairing identity.
Soundness needs agreement on what is read, even if two addresses coincide.
Completeness and privacy have separate placement requirements.

The [production entry point](../../src/composition/recovery.rs) shares
`begin_with_oracle` with the [translated prefix proof](../../verification/Rust/Begin.lean).
This includes the canonical public packing into 26 words, the proof length
check and the 2,016-byte frame at packet log 21. The ciphertext starts at
offset zero. The basis scalar starts at byte 1,918 and the digest at byte
1,934. The channel buffers the last 16 public bytes and absorbs the scalar
before the first root.

[First.lean](../../verification/Rust/First.lean) connects the actual
`Key.bind_first` call. Its key condition is two anchors, a stage size of
65,536 and four fresh rounds. From those data Lean derives dimension 20,
checks the root observation, reads 40 field elements from 11 compression
blocks and proves the point order. The two answers enter the channel
only after both points are drawn. The proof preserves the history even
when the attacker has queried some of those counters already.

[InnerReplay.lean](../../verification/Rust/InnerReplay.lean) connects the
translated `verify_inner_transcript` to the same history. It begins with
the two buffered answers, checks the 14-coordinate draw, absorbs all 63
skip messages, checks the skip filter and constructs the full packet
point. It follows the 21 sumcheck rounds, the three mixing coefficients
and the seven Frobenius rounds. Each successful Rust filter applies to
the value used in the game. The proof relates the returned challenges
and the final chaining value to the inputs of `Crossing.game`.

[InnerAlgebraic.lean](../../verification/Rust/InnerAlgebraic.lean)
proves the inner algebraic replay and bridge expansion, including the
skip and sumcheck weights, Frobenius target, helper coefficients and
the public functional. [Crossing.lean](../../verification/Rust/Crossing.lean)
then checks `verify_crossing` at port log 17. The proof ties the returned
batch to the plan for the exact statement, the two responses and the
mask value. It checks the nonzero response challenge, the two mixing
coefficients, the 2,696 weights, the 16-bit nonce and the work and
nonzero tests on the mask coefficient. It proves the target equation
and tracks all four draws in the same history.

The switch needs the inverse Frobenius at powers 64, 32, 16, 8, 4,
2 and 1. [WordBasis.lean](../../verification/Rust/WordBasis.lean)
checks the native bit order and coordinate-wise squaring.
[Galois.lean](../../verification/Rust/Galois.lean) proves that one pass
builds the forward and inverse images needed by the switch.
[SwitchBasis.lean](../../verification/Rust/SwitchBasis.lean) relates all
seven passes over those images to the challenges in the expansion.
Each pass tabulates the inverse map once for all 128 inputs.

[Dual.lean](../../verification/Ironwood/Inner/Dual.lean) derives the trace
dual for the same tower from the two power bases. [TraceDual.lean](../../verification/Rust/TraceDual.lean)
checks the translated synthetic division and `GaloisTables::build`,
including the inversion and the low and high halves of the result.
[ByteTable.lean](../../verification/Rust/ByteTable.lean) proves that the
table entries are subset sums for any initial scratch contents.
[ByteLookup.lean](../../verification/Rust/ByteLookup.lean) and
[ByteMap.lean](../../verification/Rust/ByteMap.lean) identify Rust's
little-endian lookup with evaluation of a binary-linear map on the
same basis. The table builder proof concerns the returned value.
The global cache still needs to be connected to the table builder.

[Karatsuba.lean](../../verification/Rust/Karatsuba.lean) checks that the
translated 64-coefficient product accumulates the ordinary convolution,
including its zero final slot. [PolyReduction.lean](../../verification/Rust/PolyReduction.lean)
checks reduction modulo `X^64 + X^4 + X^3 + X + 1`.
[PolyProduct.lean](../../verification/Rust/PolyProduct.lean) proves that
pairing the reduced result with any sequence satisfying that recurrence
gives the double sum over the original inputs. This lets the adjoint use
the same multiplication proof for every shift of the sequence.

[Hankel.lean](../../verification/Rust/Hankel.lean) takes the top coefficient
of each reduced monomial. Its first 127 values explain the reversal
and four corrections in [Encode64.lean](../../verification/Rust/Encode64.lean).
[Transpose64.lean](../../verification/Rust/Transpose64.lean) checks the
transposed product. [TowerAdjoint.lean](../../verification/Rust/TowerAdjoint.lean)
then proves that Rust's `encode_omega` followed by `tower_poly_mul_adj`
implements [Profiles.adjoint](../../verification/Ironwood/Inner/Profiles.lean)
for every additive map and all 128 input coefficients. This includes
the last shift across the 64-coefficient boundary.

[Columns.lean](../../verification/Rust/Columns.lean) proves that the
verifier's `columns` routine returns all 128 weighted bit sums for
any indexed sequence of word and weight pairs. It uses the same
four-bit buckets for frame invocations and trace-dual lane profiles.
[Scatter.lean](../../verification/Rust/Scatter.lean) checks the bucket
updates. [Digit.lean](../../verification/Rust/Digit.lean) checks that
folding a digit emits its highest bit sum and preserves the others.
The prover retains its separate six-bit and NEON implementations.

[SwitchTable.lean](../../verification/Rust/SwitchTable.lean) checks
`Switch::prepare` given the Galois tables and the seven challenges. It
also proves that a lane table and an invocation table each evaluate
a weighted sum of switched products. [Coefficient.lean](../../verification/Rust/Coefficient.lean)
checks the shared loop over nonzero lanes.
[Profile.lean](../../verification/Rust/Profile.lean) proves that either
branch of `Switch::contract` computes the same profile. Its traversal
hypothesis says that the source folds the weights in the specified sum.
[Indexed.lean](../../verification/Rust/Indexed.lean) discharges it for
an indexed sequence given the values of its input function.

[CopyRun.lean](../../verification/Rust/CopyRun.lean) discharges the traversal
for copy runs with in-bounds addresses and a specified weight function.
[CopySlots.lean](../../verification/Rust/CopySlots.lean) and
[CopyBatches.lean](../../verification/Rust/CopyBatches.lean) check both
loops, including all occurrences of repeated batch IDs.
[Relocate.lean](../../verification/Rust/Relocate.lean) checks port selection,
the 16-bit split between frame and offset, and relocation before division
by two. The result identifies the sum over the stored columns. The link
from those columns to the certified copy constraints remains open.

[Masks.lean](../../verification/Rust/Masks.lean) proves that the translated
`MaskSchedule::build` supplies the count and ordered addresses.
[MaskRuns.lean](../../verification/Rust/MaskRuns.lean) checks the endpoints
against the number of free pairs at each fold. [MaskIterator.lean](../../verification/Rust/MaskIterator.lean)
proves that each step consumes the next address of a strided interval.
[MaskOrder.lean](../../verification/Rust/MaskOrder.lean) shows that all
visited positions are marked, in strictly increasing order. Their number
is the full cardinality, so the iterator agrees with `Weights.order` at
every index.

[MaskDot.lean](../../verification/Rust/MaskDot.lean) uses this order to
verify the native accumulator against the inner product with the scattered
weight vector. [MaskTerminal.lean](../../verification/Rust/MaskTerminal.lean)
connects `MaskWeights::terminal` to the bridge. For address `a` it multiplies
the terminal word at `a / 8192` by the coefficient at `a % 8192`.
[Precomp.lean](../../verification/Rust/Precomp.lean) checks the NEON
fixed-challenge multiplier. [Equality.lean](../../verification/Rust/Equality.lean)
proves that the translated `eq_table_boolean` builds the multilinear basis
coefficients in little-endian order. The proof of `MaskRuns.fromFolds`
takes the fold challenges and terminal word as inputs. The stage proof
below identifies these with the transcript and reconstructed word.

[Replay.lean](../../verification/Rust/Replay.lean) separately proves that
successful field and position draws advance the same table game. It covers
the nonce and work checks, field order, sorted unique positions, next
chaining value and query history. For instance the 2,696 mask weights use
counter zero and 674 further blocks.

[Wire.lean](../../verification/Rust/Wire.lean) checks the production
`read_and_verify_positions` call, including its four-byte nonce, given
the stage parameters and aligned input. [Ordered.lean](../../verification/Rust/Ordered.lean)
uses the returned length check to identify the increasing enumeration
of the sampled set, including when a candidate repeats. It proves agreement
with `Query.game` for every continuation and consistent initial history.
[History.lean](../../verification/Rust/History.lean) accounts for the calls
that Rust retains across a squeeze. [Resume.lean](../../verification/Rust/Resume.lean)
lets the transcript resume at the extended Merkle history with its pending
bytes intact.

`Wire.lean` also proves that `reader.finish()` succeeds exactly when Lean
consumed the entire tail.
The stage proof maintains alignment between Rust's original slice and
Lean's tail bytes through every successful read.

[OuterFields.lean](../../verification/Rust/OuterFields.lean) matches the
production field reader to `WireIn.take` and checks the channel state
after absorbing those fields. [OuterDraw.lean](../../verification/Rust/OuterDraw.lean)
checks four-byte bounded nonces, tagged field vectors and the fold work
limit. Each successful draw agrees with `Squeeze.prepare` for every
consistent prior history and continuation.

[FoldEntry.lean](../../verification/Rust/FoldEntry.lean) derives the first
stage entry from the parsed frame, bound anchors, bridge output, checked
key and the translated `Deferred::new`. [Offset.lean](../../verification/Rust/Offset.lean)
identifies the target difference as the pairing of the plan coefficients
with the public prefix, using zero for every private slot. It proves that
the final coefficient of the translated Boolean equality table equals the
product of all challenges. The remaining terminal proof must show that
the Rust contraction applies this coefficient to the same public pairing.

[FoldStage.lean](../../verification/Rust/FoldStage.lean) proves that a
successful translated `Deferred::reduce` executes the whole `Lane.game`
for a stage. Its inputs include the checked descriptor, a matching entry
claim and anchors, an aligned reader, a clean channel and capacity for
the stage. It returns the exit equations, fold path, reader and oracle
history for every continuation. The proof works for all three schedules.

* [FoldLoop.lean](../../verification/Rust/FoldLoop.lean) matches the
  increasing Rust loop index to the decreasing game dimension.
* [FoldRound.lean](../../verification/Rust/FoldRound.lean) combines the
  [translated control flow](../../verification/Rust/FoldCalls.lean)
  and [transcript](../../verification/Rust/FoldTranscript.lean).
  [FoldMessage.lean](../../verification/Rust/FoldMessage.lean) identifies
  the header and endpoint pairs from arbitrary input bytes.
  [ProbeDraw.lean](../../verification/Rust/ProbeDraw.lean) checks coordinate
  order. [FoldDraw.lean](../../verification/Rust/FoldDraw.lean) checks
  the scalar followed by fresh weights, or just the scalar at exit.
* [FoldStep.lean](../../verification/Rust/FoldStep.lean) checks the singular
  projection test, [target and slopes](../../verification/Rust/FoldValue.lean),
  [fresh evaluations](../../verification/Rust/Fresh.lean) and
  [batching](../../verification/Rust/Mix.lean). The last round keeps
  the fresh equations after the projected anchors. Earlier rounds add
  their weighted values to the target and save each point and weight.
  Rust defers the public contribution to the terminal check. The target
  difference is the initial offset multiplied by the product of all
  challenges so far. The proof requires no division by a challenge.

[Reconstruct.lean](../../verification/Rust/Reconstruct.lean) checks the
projection and recovery of the omitted lane in the reusable leaf buffer.
[MerkleLeaf.lean](../../verification/Rust/MerkleLeaf.lean) checks the
little-endian lane packing, stage and position counter, first and last
block flags and chaining values. [MerklePrefix.lean](../../verification/Rust/MerklePrefix.lean)
checks the in-place sparse tree walk against `Tree.levels`. The Rust
frontier now takes the caller's mutable compression oracle directly.
For each successful path, Lean proves the exact sibling count and the
same first-answer history even when the digest window contains later
messages. [Authentication.lean](../../verification/Rust/Authentication.lean)
combines these results for the translated `outer::opening::authenticate`.
Given the aligned reader, path, positions, values, transmitted lanes and
stage dimensions, a successful call returns precisely the sibling slice
used by `Tree.batch`, checks the expected root and advances the reader by
32 bytes per sibling. [Opening.lean](../../verification/Rust/Opening.lean)
composes the production field read and authentication with any continuation
of `Opening.authenticate`. The continuation sees the channel state after
the fields and the shared history after the Merkle queries.

[StageCalls.lean](../../verification/Rust/StageCalls.lean) inverts a
successful translated `verify_open_stage` call. [StageOpening.lean](../../verification/Rust/StageOpening.lean)
proves that both branches use the correct lane count and resume the
channel after [sibling absorption](../../verification/Rust/Siblings.lean).
[Schedule.lean](../../verification/Rust/Schedule.lean) checks all three
extracted Rust `STAGES` descriptors against the game, including the
reversed indexing of fresh counts, work bits and digest layouts.
It proves the translated `Encoder::new` produces the required descriptor
and normalized domain for each stage. [Key.lean](../../verification/Rust/Key.lean)
verifies `outer::Key::new`, including the closure passed to
`std::array::from_fn`. Indexing the resulting array supplies the
stage descriptor and table together. This discharges the first entry's
parameter condition in `knowledge_bound`.
Given the schedule, path, root, prior message and aligned input,

* [StageLink.lean](../../verification/Rust/StageLink.lean) matches both
  nonterminal openings to `Linkage.disclose` up to the weight nonce.
  It identifies the sorted positions, the values read from the proof,
  the next unread byte and the complete oracle history. The separate
  `Stage.drawWeights` theorem checks the link nonce and weight order
  given the vector length. Anchors precede fresh evaluations, then
  authenticated positions follow. In [LinkBatch.lean](../../verification/Rust/LinkBatch.lean),
  `Fold.handoff` combines the successor digest, sampled points, anchor
  answers, old opening and weight draw against `Linkage.game`. It derives
  the vector length from the actual pending buffer and position count.
  The translated `Deferred::combine` adds the weighted probes and
  authenticated values to the target, preserving the public correction.
  The retained link stores the split index and reuses the draw allocation.
  No prefix is moved or copied. [FoldedSum.lean](../../verification/Rust/FoldedSum.lean)
  verifies `Link::value` on the weight suffix and the challenges drawn
  after the link was recorded. For a normalized code coordinate `x`,
  a binary fold at `r` gives the factor `1 + r * (1 + x)`.
  [Scale.lean](../../verification/Rust/Scale.lean) checks the product over
  these factors. [FoldedValue.lean](../../verification/Rust/FoldedValue.lean)
  proves the remaining factors evaluate the terminal word, using the
  same native evaluator as the final opening. This allows the verifier
  to sum the 94 weighted values directly. Only the prover needs the
  dense transpose.
* [Stages.lean](../../verification/Rust/Stages.lean) decomposes a successful
  translated `Key::verify_stages` call on a configured key. The driver
  uses encoders 0, 1 and 2 in order, with two transitions and a final
  disclosure. [Transition.lean](../../verification/Rust/Transition.lean)
  proves the correspondence for each nonterminal transition from a
  matching entry and reader state, given the stage descriptors and
  capacity bounds. It follows the folds, next entry, Merkle opening and
  weight draw through the update of the deferred target and link.
  The next entry is ready for the following stage with the same
  compression history as the Lean game.
* [Echelon.lean](../../verification/Rust/Echelon.lean) proves that
  successful forward elimination on a square system with one appended
  right-hand side yields a unit upper triangular system with the same
  solutions. A column without an available pivot causes immediate rejection. [Pivot.lean](../../verification/Rust/Pivot.lean)
  checks the normalization and elimination operations on the augmented
  equations. [Back.lean](../../verification/Rust/Back.lean) proves that
  the Rust reverse loop computes the unique solution. At each step,
  matching the computed suffix is equivalent to satisfying all equations
  processed so far.
* [Solve.lean](../../verification/Rust/Solve.lean) connects the translated
  `reconstruct` to `Terminal.reconstruct` on success. [System.lean](../../verification/Rust/System.lean)
  and [Residual.lean](../../verification/Rust/Residual.lean) prove that
  the equations built from the 27 anchors and five final probes hold
  precisely when the complete word satisfies those probes. Rust computes
  the first 32 coordinates and appends the 96 disclosed coordinates.
  [Disclosure.lean](../../verification/Rust/Disclosure.lean) follows the
  final reduction through disclosure and authentication of that same
  word, leaving the ordinary linear equation as the final test.
* [StageLast.lean](../../verification/Rust/StageLast.lean) matches the
  terminal opening to `Last.authenticate` given the packed reconstructed
  word and a normalized domain table. It returns the mathematical
  terminal test. The final comparison is covered below. [Subfield.lean](../../verification/Rust/Subfield.lean)
  and [TerminalValues.lean](../../verification/Rust/TerminalValues.lean)
  prove the native weighted sum given the coordinates and weights,
  including delayed reduction and the order of evaluations.
  [Monomials.lean](../../verification/Rust/Monomials.lean) proves the
  weight generator fills the upper half at each step with multiples of
  the lower half. A zero coordinate leaves precisely those slots zero.
  [Coordinates.lean](../../verification/Rust/Coordinates.lean) checks the
  table lookup and addition of the selected address bit. [Evaluation.lean](../../verification/Rust/Evaluation.lean)
  identifies the resulting weighted sum with the ordinary RS encoding
  for every word. [Subspace.lean](../../verification/Ironwood/Verifier/Subspace.lean)
  proves the recurrence and lookup identity from the product over the
  subspace. [Basis.lean](../../verification/Rust/Basis.lean) proves the
  normalized basis update, including nonzero inversion. [Layer.lean](../../verification/Rust/Layer.lean)
  verifies the XOR table for every subset of that basis. [Domain.lean](../../verification/Rust/Domain.lean)
  composes them to prove all lengths and cell values of Rust's
  `Domain::new(2^h, 2^m)` for `6 ≤ m ≤ h < 32`.

[Pipeline.lean](../../verification/Rust/Pipeline.lean) follows a successful
translated `Key::verify_stages` from the parsed frame and bridge output.
For any consistent prior compression log, it identifies the resulting log
and the output of `Pipe.run` up to the ordinary linear test. The Lean
reader and Rust reader have identical unread bytes, and all stages retain
the original tail. Thus `Wire.finish` can relate the last Rust offset to
the length of that exact tail. The proof records how each probe and link
was inserted for use in verifying the final contraction.

[Buffers.lean](../../verification/Rust/Buffers.lean) derives the 13
challenges, bounds on every stored point and the two links with nine
and five challenges remaining. It also propagates zero quadratic
coefficients to the final equation. [Deferred.lean](../../verification/Rust/Deferred.lean)
proves that the production `Deferred::terminal` computes the sum of
the weighted mask, the deferred probes and those two links on the same
reconstructed word. [ProbeTerms.lean](../../verification/Rust/ProbeTerms.lean)
checks the split of each point at its last seven coordinates.
[LinkTerm.lean](../../verification/Rust/LinkTerm.lean) checks the position
order and the slice of weights after the probes. Rust contracts each
requested RS evaluation directly, using the same domain evaluator
as the terminal opening. It stores the split index so the two parts
of the weight vector can be read without moving either part.

[LowWeights.lean](../../verification/Rust/LowWeights.lean) checks the first
56 or 38 entries of the weighted evaluation vector. The [correction](../../verification/Rust/Correction.lean)
multiplies them by the public scalar. At each source index the quotient
selects a terminal value and the remainder selects its fold weight.
[LinkDot.lean](../../verification/Rust/LinkDot.lean) proves that adding these
terms evaluates the same basis change that the encoder applies to the word.

[HistoryDot.lean](../../verification/Rust/HistoryDot.lean) reads the
three stages backwards from the 128 reconstructed values. Each fold
of the coefficients corresponds to weighting that word by one more
challenge. [ChainDot.lean](../../verification/Rust/ChainDot.lean) proves
that batching a probe adds the same quantity to the ordinary equation
and the stored probe sum. [LinkDot.lean](../../verification/Rust/LinkDot.lean)
does the same for the two changes of dimension and the sampled RS
positions. These equalities hold at zero challenges too.

[FinalEquation.lean](../../verification/Rust/FinalEquation.lean) uses
those identities to reduce the final comparison to a single remaining
calculation. The application must evaluate its mixed linear coefficients
on the pulled word and add the public term times the product of all
13 challenges. This is the specification `Fold.linearValue`.

[Consumption.lean](../../verification/Rust/Consumption.lean) combines
the comparison and `reader.finish()` with the stage proof. If the
application returns `Fold.linearValue`, acceptance implies that Lean
accepts with the same completed compression log and consumes the exact
remaining bytes.

[PublicPairs.lean](../../verification/Rust/PublicPairs.lean) proves that
`public_words` followed by `pack_witness_f128` gives exactly the first
13 field elements of the binary circuit on the submitted statement.
[PadEval.lean](../../verification/Rust/PadEval.lean) checks the native
pad and helper evaluation given their placement. [PadClaim.lean](../../verification/Rust/PadClaim.lean)
identifies its value and separates it from the circuit pairing. In that
pairing the public prefix is scaled by the all-ones equality coefficient,
the product of the 13 challenges. Private pairs read the pulled word at
the address assigned by the layout.

The two loops over terminal positions and sibling digests are methods
on the domain and channel. This isolates their borrows for Aeneas.
The sibling slice borrows the original proof buffer throughout.
The terminal solver uses indexed loops and a separate pivot elimination
function so the translation exposes its arithmetic and slice updates.

### Outstanding obligations

* Prove [`CircuitPairing`](../../verification/Rust/Application.lean) for
  the production Frobenius contraction. This is a deterministic identity
  on the packed statement, switched coefficients and folded values.
  It has no oracle or verifier acceptance hypothesis. The stored copy columns,
  frame operand programs, terminal weights and parallel reductions
  still have to be related to the certified circuit.
* Connect the loaded circuit, private addresses and dimensions to the
  certified circuit. Show that compilation uses `MaskSchedule::build`
  and the returned `CompositionLayout::extras` for that circuit. The
  placement and circuit checks compare one artifact. The domain digest
  is computed once during circuit preparation. The bound holds for
  every fixed digest, and the digest derivation itself is outside the
  translation. The theorem starts with canonical
  `public_words` input and makes no promise for arbitrary limb slices.
* Review Charon and Aeneas translation and the external definitions for
  [field values](../../verification/Rust/Leaf/TypesExternal.lean) and
  [machine primitives](../../verification/Rust/Leaf/FunsExternal.lean).
  Lean proves the translated [NEON multiplication and squaring](../../verification/Rust/Simd.lean),
  [inversion](../../verification/Rust/Scalar.lean), lane accessors, XOR and
  equality. This relies on the little-endian two-limb layout, constants,
  transmute and instruction semantics, including carryless multiplication
  and byte-table lookup. The external definitions also model Rust's
  `Option` propagation, splitting a slice into its first element and
  remaining suffix, and `slice::as_chunks` as full arrays plus the unused
  suffix. The models of `Vec::remove`, `Vec::append` and `Vec::truncate`
  erase the allocator and model the resulting lists, assuming allocation
  succeeds. Truncation keeps the requested prefix or the whole vector
  if it is shorter. The copy batch's prover-only `OnceLock` cache
  is represented by an optional value. The verifier traversal proof
  holds for every value of that field.
  The build checks for the AArch64 reduction kernel.
  Other architectures, compiler and binary remain outside this proof.
  The ideal oracle replaces compression,
  including both the chaining and XOF views. Concrete BLAKE3 security
  remains an assumption.

## Reproduce

Run `./check compression` for the [mathematical audit](../../verification/AuditCompression.lean).
Run `./check rust` for [fresh translation](../../verification/CheckRust.sh)
and the [Rust audit](../../verification/AuditRust.lean). The latter needs
`AENEAS_HOME` pointing to a checkout containing `aeneas`, `charon` and
`backends/lean`. It defaults to `$HOME/.local/share/aeneas-tools/aeneas`.
The backend must use the same Lean toolchain as this project. Tested with
Aeneas `nightly-2026.12.03-bdd300b` and Charon `0.1.332` at `c15e066e`.
Both audits print theorem statements and check axiom dependencies. Inspect
the hypotheses as well as the axioms. The audit prints `CircuitPairing`
and `PadSum.Placed` explicitly because theorem hypotheses do not appear
in an axiom report.
