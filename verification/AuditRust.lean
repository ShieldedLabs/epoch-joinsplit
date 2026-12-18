import Checks
import Rust.Prepared
import Rust.CopyRun
import Rust.MaskTerminal
import Rust.StageLink
import Rust.StageLast
import Rust.Schedule
import Rust.OuterFields
import Rust.OuterDraw
import Rust.Transition
import Rust.Back
import Rust.Pipeline
import Rust.Consumption
import Rust.PublicPairs
import Rust.PadClaim
import Rust.FriendlyPoint
import Rust.FoldedSum

open Ironwood.Verifier.Rust
#check Native.ByteTable.filled
#check Native.ByteTable.read64
#check Native.ByteTable.read128
#check Native.ByteTable.represents
#check Native.SwitchBasis.prepared
#check Native.SwitchBasis.common
#print Native.SwitchBasis.Tables
#check Native.SwitchBasis.built
#check Native.xor_eq
#check Native.compare_eq
#check Native.mul_ok
#check Native.scale
#check Native.equality
#check Native.folded
#check Native.folded_sum
#check Native.low_sum
#check Native.corrected
#check Fold.sheared
#check Native.inv_eq
#check Native.sq_ok
#check Native.skip_domain_eq
#check Native.skip_filter_eq
#check Native.full_packet_initial
#check EntryCodec.statement
#check EntryCodec.parse_frame
#print EntryCodec.Decoded
#print EntryCodec.Matches
#check EntryCodec.begin_with_oracle
#print Framing.keyOracle
#print Framing.Stored
#check Cursor.start
#check Cursor.read
#check Draw.verified_fields
#check Positions.verified_positions
#check Replay.fields
#check Replay.positions
#check Replay.plain
#check Replay.tagged
#check Replay.first
#check Replay.high
#check Replay.masks
#check Wire.take_fields
#check Wire.receive
#check Wire.bounded
#check Wire.fold_coins
#check Wire.digest
#check Wire.window
#check Wire.advance
#check OuterMerkle.toDigest_inj
#check OuterMerkle.digest_eq_spec
#check OuterMerkle.hash_parent_with_eq
#check OuterMerkle.hash_leaf_with_eq
#check OuterMerkle.prefix_with_oracle_eq
#check OuterMerkle.reconstruct_leaf_eq
#check OuterMerkle.inverse
#check OuterMerkle.authenticate_eq
#check OuterMerkle.opening
#check Wire.query
#check Native.Monomials.weights
#check Native.terminal_value
#check Native.terminal_values
#check Native.coordinates
#check Ironwood.Verifier.Subspace.recurrence
#print Native.Table
#check Native.Table.evaluate
#print Stage.Parameters
#print Stage.Descriptor
#print Stage.Prepared
#check Native.Basis.domain
#check Stage.first
#check Stage.second
#check Stage.third
#check Stage.key
#check Stage.Configured.entry
#print MaskRuns.Prepared
#check MaskRuns.build
#check MaskRuns.Prepared.iterator
#check MaskRuns.advance
#check MaskRuns.ordered
#check MaskRuns.evaluate
#check MaskRuns.bridge
#check Native.precompute
#check Native.Equality.basis_eq
#check Native.Equality.table
#check MaskRuns.fromFolds
#check Stage.link
#check Stage.drawWeights
#check Wire.sample
#check Wire.foldDraw
#check Fold.target
#check Fold.project
#check Fold.fresh
#check Fold.mix
#check Wire.foldTranscript
#check Fold.round
#check Fold.reduce
#check Fold.offset
#check Fold.factor
#check Fold.init
#check Fold.firstReady
#check Fold.successor
#check Fold.combine
#check Fold.handoff
#check Stage.driver
#check Stage.transition
#check Stage.disclosure
#check Fold.transition
#check Gauss.forward
#check Gauss.back
#check Gauss.reconstruct
#check Fold.disclose
#check Fold.pipeline
#check Native.probes
#check Native.StoredLink.value
#check Fold.History.buffers
#check Fold.History.holds_iff
#check Fold.terminal
#check Fold.adjoint
#check Fold.initial_test
#check Fold.probe_dot
#check Fold.Chain.dot
#check Fold.encoded
#check Fold.Carried.dot
#check Fold.History.dot
#check Fold.terminal_iff
#check Fold.consume
#check Statement.pack_public
#check Statement.packed_statement
#check PadSum.reads
#check PadSum.sum_loop
#check PadSum.eval
#check PadSum.evaluated
#check PadSum.total_eq
#check PadSum.linear
#check Stage.last
#check Wire.initial
#check Wire.positions
#check Wire.finish
#check Framing.fields_loop
#print First.Parameters
#print First.Bound
#check First.bind_first
#check First.play
#print InnerReplay.Represents
#check InnerDraw.initial
#check InnerDraw.send
#check InnerDraw.filtered
#check Driver.rounds
#check Driver.frob
#check InnerReplay.transcript_eq
#print BridgeProof.Represents
#check Native.Convolution.sixtyFour
#check Native.Convolution.multiply
#print Native.Convolution.Prepared
#check Native.Convolution.prepare_map
#check Native.Convolution.adjoint
#print Native.Columns.Pairs
#check Native.Columns.subset
#print Native.SwitchBasis.Valid
#check Native.SwitchBasis.prepare
#check Native.SwitchBasis.invocations
#print Native.SwitchBasis.Traversal
#check Native.SwitchBasis.contract
#check Native.SwitchBasis.indexed
#check Native.Copy.location
#print Native.Copy.Checked
#check Native.Copy.fold
#check Native.Copy.copies
#check Native.mac
#check Native.finish
#check Native.dot_eq
#check InnerAlgebraic.replay_inner_algebraic_eq
#check InnerAlgebraic.bridge_expand_eq
#check BridgeDraw.weights
#check BridgeDraw.alpha
#check BridgeProof.crossing
#print acceptsCall
#print CircuitPairing
#print PadSum.Placed
#check verified_calls
#check application
#check knowledge_bound
#check PadSum.extras
#check PadSum.place
#check assembled
#check knowledge_checked

run_cmd auditAxioms [
  ``Native.ByteTable.filled,
  ``Native.ByteTable.read64,
  ``Native.ByteTable.read128,
  ``Native.ByteTable.represents,
  ``Native.SwitchBasis.prepared,
  ``Native.SwitchBasis.common,
  ``Native.SwitchBasis.built,
  ``Native.xor_eq, ``Native.compare_eq, ``Native.mul_ok, ``Native.inv_eq, ``Native.sq_ok,
  ``Native.skip_domain_eq, ``Native.skip_filter_eq, ``Native.full_packet_initial,
  ``EntryCodec.statement, ``EntryCodec.parse_frame, ``EntryCodec.begin_with_oracle,
  ``Draw.verified_fields, ``Positions.verified_positions,
  ``Replay.fields, ``Replay.positions, ``Replay.plain, ``Replay.tagged, ``Replay.first, ``Replay.high, ``Replay.masks,
  ``Wire.take_fields, ``Wire.receive, ``Wire.bounded, ``Wire.fold_coins,
  ``Wire.digest, ``Wire.window, ``Wire.advance,
  ``OuterMerkle.toDigest_inj, ``OuterMerkle.digest_eq_spec, ``OuterMerkle.hash_parent_with_eq,
  ``OuterMerkle.hash_leaf_with_eq, ``OuterMerkle.prefix_with_oracle_eq,
  ``OuterMerkle.reconstruct_leaf_eq, ``OuterMerkle.inverse, ``OuterMerkle.authenticate_eq, ``OuterMerkle.opening,
  ``Wire.following_fields, ``Wire.query, ``OuterMerkle.resume_eq, ``OuterMerkle.reset,
  ``Native.Basis.advance_eq, ``Native.Basis.layer_eq, ``Native.Basis.domain,
  ``Ironwood.Verifier.Subspace.recurrence, ``Native.coordinates, ``Native.Table.evaluate, ``Stage.first, ``Stage.second, ``Stage.third,
  ``Stage.key, ``Stage.Configured.entry,
  ``MaskRuns.build, ``MaskRuns.Prepared.iterator, ``MaskRuns.advance, ``MaskRuns.ordered,
  ``MaskRuns.evaluate, ``MaskRuns.bridge,
  ``Native.precompute, ``Native.Equality.basis_eq, ``Native.Equality.table, ``MaskRuns.fromFolds,
  ``Native.Monomials.weights, ``Native.terminal_loop, ``Native.terminal_value, ``Native.terminal_values,
  ``Native.mul_base, ``Native.scale, ``Native.equality, ``Native.folded, ``Native.folded_sum,
  ``Native.low_add, ``Native.low_sum, ``Native.corrected, ``Native.primary_tapped, ``Native.secondary_tapped,
  ``OuterMerkle.siblings_eq, ``Stage.calls, ``Stage.Opened.play, ``Stage.link, ``Stage.drawWeights, ``Wire.sample, ``Stage.last,
  ``Wire.foldDraw, ``Fold.target, ``Fold.project, ``Fold.fresh, ``Fold.mix, ``Wire.foldTranscript, ``Fold.round, ``Fold.reduce,
  ``Fold.offset, ``Fold.factor, ``Fold.init, ``Fold.firstReady, ``Fold.successor, ``Fold.combine, ``Fold.handoff,
  ``Stage.driver, ``Stage.transition, ``Stage.disclosure, ``Fold.transition,
  ``Gauss.pivot, ``Gauss.search, ``Gauss.swap, ``Gauss.forward, ``Gauss.back,
  ``Gauss.table, ``Gauss.build, ``Gauss.unique, ``Gauss.reconstruct, ``Fold.disclose, ``Fold.pipeline,
  ``Native.probes, ``Native.baseTerm_eq, ``Native.StoredLink.value,
  ``Fold.History.buffers, ``Fold.History.holds_iff, ``Fold.terminal,
  ``Fold.adjoint, ``Fold.initial_test, ``Fold.probe_dot, ``Fold.Chain.dot,
  ``Fold.encoded, ``Fold.sheared, ``Fold.link_total, ``Fold.Carried.dot, ``Fold.History.dot, ``Fold.terminal_iff,
  ``Fold.consume, ``Statement.pack_public, ``Statement.packed_statement,
  ``PadSum.reads, ``PadSum.sum_loop, ``PadSum.eval,
  ``PadSum.evaluated, ``PadSum.total_eq, ``PadSum.linear,
  ``Wire.initial, ``Wire.nonce, ``Wire.positions, ``Wire.finish,
  ``Framing.fields_loop, ``First.bind_first, ``First.play,
  ``InnerDraw.initial, ``InnerDraw.send, ``InnerDraw.filtered,
  ``Driver.rounds, ``Driver.frob, ``InnerReplay.transcript_eq,
  ``Native.Convolution.sixtyFour, ``Native.Convolution.multiply,
  ``Native.Convolution.prepare_map, ``Native.Convolution.adjoint,
  ``Native.Columns.subset,
  ``Native.SwitchBasis.prepare, ``Native.SwitchBasis.invocations,
  ``Native.SwitchBasis.contract, ``Native.SwitchBasis.indexed,
  ``Native.Copy.location, ``Native.Copy.fold, ``Native.Copy.copies,
  ``Native.mac, ``Native.finish, ``Native.dot_eq,
  ``InnerAlgebraic.replay_inner_algebraic_eq, ``InnerAlgebraic.bridge_expand_eq,
  ``BridgeDraw.weights, ``BridgeDraw.alpha, ``BridgeProof.crossing,
  ``CompressionWords.encoded, ``Framing.read_encode, ``verified_calls, ``application,
  ``refines, ``knowledge_bound, ``PadSum.extras, ``PadSum.place, ``assembled, ``knowledge_checked]
