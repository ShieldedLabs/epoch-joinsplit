import Boundary.Compression.OuterWire
import Boundary.Compression.OuterPath
import Boundary.Compression.OuterGame

/-! Reaching an outer draw. The suffix of a replay fixes its pending
block even for earlier prefixes containing only the parent CVs. -/
noncomputable section
namespace Ironwood.Boundary.Simulator.Flow.Format
open Drift Security FieldStream Speculation
open scoped Classical
set_option maxHeartbeats 830000
set_option maxRecDepth 5600

variable {A Y X : Type} {bits : ℕ} (a : Format A bits) (s : Split Y)
    {g : Context} {x : A} {i : BitVec 64} {cv : Digest} {m : RawLog}
    {P : Channel.Table → Prop} {start : Channel.Table → Digest}
    {k : (Fin a.blocks → Chunk) → Flow} {next : Digest → Y → Game (Option X)} {z : X}

theorem fixed (f : Channel.Table) (d : Digest) (v : A) (j : BitVec 64) :
    let out := absorbPath f a.blocks d (Frame.full (a.toFields v))
    a.block f d v j = Channel.block ⟨out.1,Frame.suffix (Frame.last (a.toFields v)),[]⟩ bits j := by
  rw [block,Frame.family,Frame.prepare _ _ _ a.fit]
  rfl

theorem arrive (pos : Trail g cv (collect a.blocks k) P)
    (eq : ∀ f, P f → start f = cv) (ok : Sampling.Consistent g.table m)
    (run : Drift.Table.play g.table (Raw.program (Squeeze.game s bits next cv (a.bytes x) (some i))) m =
      (g.raw,some z)) :
    let b := a.block g.table cv x i
    ∃ p, Trail g b.1 (k (Frame.full (a.toFields x)))
      (fun f => P f ∧ a.block f (start f) x i = b) ∧
      Squeeze.Success s bits b next g p z := by
  intro b
  obtain ⟨j,hit,cut,pass⟩ := Squeeze.accepted _ _ _ ok run
  obtain rfl := Option.some.inj hit
  refine ⟨_,?_,pass⟩
  rw [bytes,Frame.prepare _ _ _ a.fit] at cut
  have path := recorded_path (ws := Frame.full (a.toFields x)) (cv := cv) ok cut
  have reached := pos.collect eq path
  unfold b
  rw [fixed]
  apply reached.weaken
  intro f h
  refine ⟨h.1,?_⟩
  rw [fixed,h.2]

theorem within (x : A) (cv : Digest) (nonce : Option (BitVec 64))
    {q : ℕ} (cap : ∀ d y, (next d y).within q) :
    (Squeeze.game s bits next cv (a.bytes x) nonce).within (a.blocks+((s.more+1+q)+1)) := by
  refine Squeeze.within _ _ _ _ _ _ ?_ cap
  simp only [bytes,fields_len,List.length_ofFn]
  have h := a.fit
  unfold Frame.Fits at h
  split at h <;> omega

end Ironwood.Boundary.Simulator.Flow.Format
