import Rust.Positions
import Boundary.Compression.OuterGame

/-! Eliminate successful production draws directly in a table replay.
The incoming log may already contain arbitrary counters of this request. -/
noncomputable section
namespace Ironwood.Verifier.Rust.Replay
open Aeneas Aeneas.Std Result Drift
open epoch_joinsplit.transcript epoch_joinsplit.field.gf128
open Ironwood.Boundary FieldStream Simulator Simulator.Flow
set_option maxHeartbeats 1000000
set_option maxRecDepth 6000

variable (f : Channel.Table) {s : Channel.State} {c : ChainedChannel}
    (stored : Framing.Stored s c) (nonce : U64)

include stored in
theorem positions (bits k : Usize) (small : bits.val < 32) (fit : k.val ≤ 2^bits.val)
    {v : alloc.vec.Vec Usize} {after : OracleChannel (List Security.Key)}
    (run : OracleChannel.verify_positions (Framing.keyOracle f) ⟨c,s.calls⟩ nonce 18#u32
      4294967296#u64 bits k = ok (.Ok v,after)) :
    nonce.val < 2^32 ∧ ∃ d p, Positions.wire small p = v.val ∧
      Framing.Stored (Channel.empty d after.oracle) after.channel ∧
      ∀ l, Sampling.Consistent f l →
        Drift.Table.play f (Raw.program (Channel.positionGame (by omega : bits.val ≤ 64)
          k.val nonce.bv s)) (Channel.log f l s.calls) =
          (Channel.log f l after.oracle,some (d,p)) := by
  obtain ⟨valid,draw,kept,calls⟩ := Positions.verified_positions f stored nonce _ bits k small fit run
  have lt : ¬ nonce.bv.toNat ≥ 2^32 := by
    exact Nat.not_le_of_lt (show nonce.val < 2^32 from valid)
  obtain ⟨⟨d,p⟩,out,eq⟩ := Option.map_eq_some_iff.mp draw
  obtain ⟨rfl,wire⟩ := Prod.mk.inj eq
  refine ⟨valid,_,p,wire,kept,?_⟩
  intro l ok
  rw [Channel.position_eq _ _ _ _ _ ok,ite_eq_right lt,calls]
  exact Prod.ext rfl out

include stored in
theorem fields {A Y : Type} (limit : U64) (bits : U32) (le : bits.val ≤ 64)
    (pred : core.ops.function.Fn A (Slice F128) Bool) (k : Usize) (a : A)
    (sp : Split Y)
    (small : sp.more+1 < 2^64)
    (fit : k.val*2 ≤ front (decide (bits > 0#u32)) + sp.more*8)
    (size : FieldTrial.count (decide (bits > 0#u32)) k.val = sp.more+1)
    {v : alloc.vec.Vec F128} {after : ChainedChannel} {log : List Security.Key}
    (run : channel.ChainedChannel.verify_fields pred (Framing.keyOracle f) c nonce bits limit
      k a s.calls = ok (.Ok v,after,log)) :
    let b := Draw.request f s nonce bits
    let z := stream f b sp.more
    Draw.ValidNonce nonce limit bits ∧ pred.call a v.deref = ok true ∧
    v.val = List.ofFn (FieldTrial.output (decide (bits > 0#u32)) z k fit) ∧
    Framing.Stored (Channel.empty (z 0).1 log) after ∧
    ∀ {X : Type} (next : Security.Digest → Y → Security.Game (Option X)) l,
      Sampling.Consistent f l →
      Drift.Table.play f (Raw.program (Squeeze.prepare sp bits.val next s nonce.bv))
        (Channel.log f l s.calls) =
      Drift.Table.play f (Raw.program (next (z 0).1 (sp.read f b))) (Channel.log f l log) := by
  intro b z
  obtain ⟨valid,paid,items,accepted,kept,calls⟩ :=
    Draw.verified_fields f stored nonce limit bits le pred k a sp.more small fit run
  refine ⟨valid,accepted,items,kept,?_⟩
  intro X next l ok
  have work : Squeeze.valid bits.val (f (key (Channel.block (Channel.prepare f s bits.val) bits.val nonce.bv) 0)) := paid
  rw [Squeeze.prepare_eq _ _ _ _ _ _ ok,
    Squeeze.draw_eq _ _ _ _ _ (Channel.consistent f ok _),ite_eq_left work,calls,size]
  simp only [recorded,counters,Channel.log,Cursor.trace,List.foldl_append]
  rfl

/-- Identify the field vector in each protocol split, before repacking it
into points or challenges. Unused limbs never enter the vector. -/
theorem plain (k : Usize) (b : Block) :
    FieldTrial.output false (stream f b (Split.plain k.val).more) k
      ((Split.minimal_plain _ _).mp le_rfl) = (Split.plain k.val).read f b := by
  rfl

theorem tagged (bits : ℕ) (le : bits ≤ 64) (k : Usize) (b : Block) :
    FieldTrial.output true (stream f b (Split.tagged bits k.val le).more) k
      ((Split.minimal_work _ _).mp le_rfl) = ((Split.tagged bits k.val le).read f b).2 := by
  rfl

theorem first (z : Batch 10) :
    Entry.pins (FieldTrial.output false z 40#usize (by decide)) = (Entry.entrySplit z).2.1 := rfl

theorem high (z : Batch 4) :
    Entry.high (FieldTrial.output true z 14#usize (by decide)) = (Entry.innerSplit z).2.2.1 := rfl

theorem masks (z : Batch 674) :
    FieldTrial.output false z 2696#usize (by decide) = (Bridge.weightsSplit z).1 := rfl

end Ironwood.Verifier.Rust.Replay
