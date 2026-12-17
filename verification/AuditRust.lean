import Checks
import Rust.Knowledge
import Rust.Wire

open Ironwood.Verifier.Rust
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
#check Wire.initial
#check Wire.positions
#check Wire.finish
#check Framing.fields_loop
#print First.Parameters
#print First.Bound
#check First.bind_first
#check First.play
#print accepts
#print Corresponds
#check knowledge_bound

run_cmd auditAxioms [``EntryCodec.statement, ``EntryCodec.parse_frame, ``EntryCodec.begin_with_oracle,
  ``Draw.verified_fields, ``Positions.verified_positions,
  ``Replay.fields, ``Replay.positions, ``Replay.plain, ``Replay.tagged, ``Replay.first, ``Replay.high, ``Replay.masks,
  ``Wire.initial, ``Wire.nonce, ``Wire.positions, ``Wire.finish,
  ``Framing.fields_loop, ``First.bind_first, ``First.play,
  ``CompressionWords.encoded, ``Framing.read_encode, ``refines, ``knowledge_bound]
