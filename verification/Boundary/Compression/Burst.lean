import Boundary.Compression.BridgeRun

/-! A streaming input followed by a fixed-size squeeze, in continuation
form. This also covers an empty input. A partial final block remains in
the channel until the squeeze. -/
noncomputable section
namespace Ironwood.Boundary.Simulator.Flow
open Drift Security FieldStream Ironwood.Inner Speculation
open scoped Classical
set_option maxHeartbeats 560000
set_option maxRecDepth 4800

def counters (b : Block) (n : ℕ) := Channel.squeezeKeys b (List.range (n+1))

def recorded (f : Channel.Table) (m : RawLog) (b : Block) (n : ℕ) :=
  Channel.log f m (counters b n)

theorem Logged.of_recorded {g : Context} {m : RawLog} {b : Block} {n : ℕ}
    (ok : Sampling.Consistent g.table m) (pre : recorded g.table m b n <+: g.raw) :
    Logged g b n := by
  intro j
  obtain ⟨u,eq⟩ := pre
  rw [← eq,Log.lookup_append,recorded,Channel.logged g.table ok
    (show key b j.val ∈ counters b n from
      List.mem_map.mpr ⟨j.val,List.mem_range.mpr j.isLt,rfl⟩)]
  rfl

theorem fields_len (xs : List GF128) : (Entry.fields xs).length = 16 * xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [Entry.fields,List.flatMap_cons,List.length_append,Entry.le128,Entry.le64,
      List.length_ofFn,List.length_cons] at ih ⊢
    omega

variable {X : Type} {n : ℕ} (cv : Digest) (xs : Channel.Bytes) (bits : ℕ) (i : BitVec 64)
    (next : Batch n → Game X)

def burst : Game X :=
  Channel.receive (fun s => FieldStream.read (Channel.block s bits i) 0 (n+1) next) (Channel.empty cv) xs

theorem burst_cost {q : ℕ} (fit : xs.length ≤ 64) (cap : ∀ z, (next z).within q) :
    (burst cv xs bits i next).within (n+1+q) := by
  have h := Channel.receive_within (q := 0)
    (fun s => read_cost (Channel.block s bits i) 0 (n+1) next cap)
    (Channel.empty cv) xs (by simp [Channel.empty]) (by simpa [Channel.empty] using fit)
  simpa only [burst,Nat.zero_add] using h

variable (f : Channel.Table) {m : RawLog}

theorem play_read (b : Block) (ok : Sampling.Consistent f m) :
    Drift.Table.play f (Raw.program (FieldStream.read b 0 (n+1) next)) m =
    Drift.Table.play f (Raw.program (next (stream f b n))) (recorded f m b n) := by
  rw [read_eq f _ _ _ _ ok,trace_eq]
  simp only [recorded,counters,List.range_eq_range',Nat.zero_add]
  rfl

theorem burst_play (fit : xs.length ≤ 56) {b : Block}
    (eq : Channel.block ⟨cv,xs,[]⟩ bits i = b) (ok : Sampling.Consistent f m) :
    Drift.Table.play f (Raw.program (burst cv xs bits i next)) m =
    Drift.Table.play f (Raw.program (next (stream f b n))) (recorded f m b n) := by
  change Drift.Table.play f _ (Channel.log f m (Channel.empty cv).calls) = _
  rw [burst,Channel.receive_eq f _ _ _ ok,Channel.chunk _ _ _ (by simp [Channel.empty]; omega)]
  simp only [Channel.empty,List.nil_append,eq]
  exact play_read next f b ok

end Ironwood.Boundary.Simulator.Flow
