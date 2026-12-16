import Boundary.Exhaustion
import Rust.Opening
import Rust.Statement
import Rust.EntryDriver
import Rust.FieldDraw
import Rust.Tagged
import Rust.Frobenius
import Rust.Rounds
import Rust.InnerReplay
import Rust.Compression
import Rust.InnerAlgebraic
import Rust.Bridge
import Rust.PositionReplay
import Ironwood.Verifier.Recovery
import AuditArithmetic

open Ironwood.Verifier
#check Rust.Authentication.refines
#check Rust.authenticates
#check Rust.Statement.publicPrefix
#check Rust.Framing.game
#check Rust.FieldTrial.game
#check Rust.EntryCodec.bound
#check Rust.InnerReplay.transcript_eq
#check Rust.InnerReplay.front_eq
#check Rust.Compression.compress_cv_table
#check Rust.Compression.compress_xof_table
#check Rust.InnerAlgebraic.replay_inner_algebraic_eq
#check Rust.InnerAlgebraic.bridge_expand_eq
#check Rust.Bridge.verify_crossing_eq
#check Rust.Bridge.front_crossing_eq
#check Rust.Positions.raw
#check Rust.Positions.adaptive
#check Rust.Positions.observed
#check Recovery.knowledge

run_cmd auditAxioms [``Rust.Statement.refines, ``Rust.Statement.publicPrefix,
      ``Rust.Framing.unpack, ``Rust.Framing.fits, ``Rust.Framing.nonce,
      ``Rust.Framing.init, ``Rust.Framing.absorb_eq, ``Rust.Framing.prepare_eq,
      ``Rust.Framing.verify_eq, ``Rust.Framing.status_cost, ``Rust.Framing.game, ``Rust.Framing.sorted_wire, ``Rust.Framing.reserved,
      ``Rust.Positions.startBatch, ``Rust.Positions.readBatch, ``Rust.FieldTrial.vector,
      ``Rust.Framing.flags, ``Rust.Positions.oracle_eq, ``Rust.Framing.checked,
      ``Rust.FieldTrial.collect_eq, ``Rust.FieldTrial.batch, ``Rust.FieldTrial.trial,
      ``Rust.FieldTrial.constructor_eq, ``Rust.FieldTrial.channel_eq,
      ``Rust.FieldTrial.Format.plain, ``Rust.FieldTrial.Format.work, ``Rust.FieldTrial.Format.map,
      ``Rust.FieldTrial.replay_draw, ``Rust.FieldTrial.simulate,
      ``Rust.Native.compare_eq, ``Rust.Driver.defaults, ``Rust.Driver.arrive,
      ``Rust.Driver.avoid_eq, ``Rust.Driver.filtered, ``Rust.Driver.frobenius,
      ``Rust.Driver.frob, ``Rust.Driver.rounds, ``Rust.Driver.rounds_checked,
      ``Rust.Native.phi8_eq, ``Rust.Native.skip_domain_eq, ``Rust.Native.skip_filter_eq,
      ``Rust.Native.friendly_coords_eq, ``Rust.Native.friendly_eq_coords_eq,
      ``Rust.Native.full_packet_point_eq, ``Rust.Native.full_packet_initial,
      ``Rust.InnerReplay.represents_tapeOf, ``Rust.InnerReplay.length_mismatch,
      ``Rust.InnerReplay.inner_pow, ``Rust.InnerReplay.transcript_eq,
      ``Rust.InnerReplay.runMessage_eq, ``Rust.InnerReplay.prefix_eq, ``Rust.InnerReplay.front_eq,
      ``Rust.Compression.b3_compressValue_eq, ``Rust.Compression.b3_chunk_eq,
      ``Rust.Compression.b3_hashValue_eq, ``Rust.Compression.hash_bytes_eq,
      ``Rust.Compression.derive_key_concat_eq, ``Rust.Compression.bytes_digestToArray,
      ``Rust.Compression.compress_cv_eq, ``Rust.Compression.compress_xof_eq,
      ``Rust.Compression.compress_xof_table, ``Rust.Compression.compress_cv_table,
      ``Rust.InnerAlgebraic.sq_eq, ``Rust.InnerAlgebraic.eq_bit_eq,
      ``Rust.InnerAlgebraic.inv_or_zero_eq, ``Rust.InnerAlgebraic.subspace_u7_len_eq,
      ``Rust.InnerAlgebraic.copy_f128_slice_eq, ``Rust.InnerAlgebraic.bit_target_eq,
      ``Rust.InnerAlgebraic.coset63_weights_and_lanes_eq,
      ``Rust.InnerAlgebraic.sumcheck_suffix_weights_eq,
      ``Rust.InnerAlgebraic.frob_inv_direct_eq, ``Rust.InnerAlgebraic.frobenius_sq_weights_eq,
      ``Rust.InnerAlgebraic.replay_frobenius_target_eq,
      ``Rust.InnerAlgebraic.matches_cts_of_frame,
      ``Rust.InnerAlgebraic.replay_inner_algebraic_eq,
      ``Rust.InnerAlgebraic.bridge_expand_eq,
      ``Rust.Bridge.folded_at_eq, ``Rust.Bridge.batched_target_eq,
      ``Rust.Bridge.batched_eval_pads_and_helpers_eq,
      ``Rust.Bridge.channel_error_msg_eq, ``Rust.Bridge.read_and_observe_fields_eq,
      ``Rust.Bridge.read_and_observe_field_eq, ``Rust.Bridge.read_and_draw_bounded_two_eq,
      ``Rust.Bridge.verify_batch_eq, ``Rust.Bridge.draw_mask_weights_eq,
      ``Rust.Bridge.verify_crossing_eq, ``Rust.Bridge.front_crossing_eq,
      ``Rust.InnerDraw.game, ``Rust.InnerDraw.room, ``Rust.InnerDraw.skip_room,
      ``Rust.FieldTrial.dispatch, ``Rust.FieldTrial.sample_eq, ``Rust.FieldTrial.entry, ``Rust.FieldTrial.initial,
      ``Rust.FieldTrial.verify, ``Rust.FieldTrial.enter_eq, ``Rust.FieldTrial.game,
      ``Rust.Framing.word_bytes, ``Rust.Framing.field_bytes, ``Rust.Framing.packed,
      ``Rust.Framing.join, ``Rust.Framing.public_loop, ``Rust.Framing.fields_loop,
      ``Rust.Framing.started, ``Rust.FieldTrial.enter_eq, ``Rust.EntryCodec.run_eq,
      ``Rust.EntryCodec.take, ``Rust.EntryCodec.digest, ``Rust.EntryCodec.nonce,
      ``Rust.EntryCodec.scalar, ``Rust.EntryCodec.array, ``Rust.EntryCodec.frob,
      ``Rust.EntryCodec.round_fields, ``Rust.EntryCodec.round_nonces, ``Rust.EntryCodec.width,
      ``Rust.EntryCodec.read_inner_eq, ``Rust.EntryCodec.read_prefix_eq, ``Rust.EntryCodec.magic_eq,
      ``Rust.EntryCodec.nonce_value, ``Rust.EntryCodec.layout,
      ``Rust.EntryCodec.matches_frame, ``Rust.EntryCodec.prefix_frame,
      ``Rust.EntryCodec.valid_size, ``Rust.EntryCodec.magic_back, ``Rust.EntryCodec.success,
      ``Rust.EntryCodec.reject, ``Rust.EntryCodec.offset, ``Rust.EntryCodec.begin_eq,
      ``Rust.EntryCodec.driver_all, ``Rust.EntryCodec.parsed, ``Rust.EntryCodec.read_eq, ``Rust.EntryCodec.driver_eq,
      ``Rust.EntryCodec.bound, ``Rust.EntryCodec.matched,
      ``Rust.Positions.sample_eq, ``Rust.Positions.beginStream, ``Rust.Positions.readWord, ``Rust.Positions.refines,
      ``Rust.Positions.fromStream, ``Rust.Positions.raw, ``Rust.Positions.adaptive, ``Rust.Positions.observed,
      ``Positions.stages, ``Positions.distribution,
      ``Rust.Authentication.refines,
      ``Frontier.opening, ``Frontier.take_iff, ``Frontier.count_eq,
      ``Rust.Authentication.prefix_eq, ``Rust.batch_eq, ``Rust.advance_eq,
      ``Rust.Fields.read_eq, ``Rust.authenticates, ``Rust.Outcome.fromWire, ``Rust.Outcome.fromLink,
      ``Recovery.recover, ``Recovery.knowledge]
