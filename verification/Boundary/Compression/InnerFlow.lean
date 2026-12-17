import Boundary.Compression.Collect

/-! A concrete interpretation of all inner squeeze families, used
online even when an adversary has not read the earlier counters. -/
noncomputable section
namespace Ironwood.Boundary.Simulator.Flow
open DriftLab Security FieldStream Ironwood.Composition Ironwood.Inner Ironwood.Privacy
open scoped Classical
set_option maxHeartbeats 950000
set_option maxRecDepth 6000
set_option synthInstance.maxSize 5500

def initialPoint (high : Entry.High) := full gf128FriendlyPrefix high

def state (high : Entry.High) (skip : Skip) (z : GF128) (w : Pads) : Sequence.State 21 :=
  let pt := initialPoint high
  Sumcheck.start (((),pt),z) pt ((LaneSkip.proposed gf128Grid.nodes (skip + w.skip)).eval z)

def skipQuestions (high : Entry.High) (ws : Fin 15 → Chunk) : Questions .skip :=
  fun b w => .skip (((),initialPoint high),unpack ws b + w.skip)

def rounds (s : Online.Stamp) (p : Online.EntryPin) (I : Circuit) (k : Draft → Flow)
    (high : Entry.High) : Flow :=
  collect 15 fun ws =>
    trial s p (by simp) (skipQuestions high ws) fun b z =>
      steps s p 21 (state high (unpack ws b) z.val) Scalars.rounds
        (finish s p I k (unpack ws b) z.val)

structure Reads (g : Context) (t : InnerTape) (b : Sequence.Blocks) (cipher : Pads) :
    Prop extends FinishReads g t b cipher where
  path : through g 15 (Bridge.resume g.table b.initial) (chunks cipher.skip) b.skip.1
  pending : ∀ j : Fin 3, Commitment.LaneCodec.quad.symm b.skip.2 (Fin.castSucc j) =
    Commitment.LaneCodec.bits (cipher.skip ⟨60+j.val,by omega⟩)
  skip : Accepted g b.skip .skip (fun _ => t.skip.val)
  sum : StepReads g t b.step 21 (Bridge.resume g.table b.skip) cipher.rounds (initialPoint t.high)

variable {g : Context} {t : InnerTape} {I : Circuit} {k : Draft → Flow}
    {b : Sequence.Blocks} {cipher : Pads}

theorem Reads.live (r : Reads g t b cipher)
    (first : Sequence.packet t g.ideal g.stamp g.pin b.initial)
    (pos : Live g (Bridge.resume g.table b.initial) (rounds g.stamp g.pin I k t.high)) :
    Sequence.Played t g.ideal g.stamp g.pin I cipher b ∧
    Live g (finalCV g.table b) (k (planned t I cipher)) := by
  unfold rounds at pos
  have atSkip := pos.collect r.path
  have pass : Pass t g.table b.skip (skipQuestions t.high (chunks cipher.skip) b.skip) :=
    r.skip.skip (t := t) fun w =>
      (((),initialPoint t.high),unpack (chunks cipher.skip) b.skip + w.skip)
  obtain ⟨skip,after⟩ := atSkip.trial r.skip.log pass
  have form := unpack_eq cipher.skip b.skip r.pending
  unfold skipQuestions at skip after
  rw [form] at skip after
  obtain ⟨sc,mid⟩ := r.sum.live I (fun w => t.start (cipher.unmask w)) Scalars.rounds
    (fun _ => rfl) (finish g.stamp g.pin I k cipher.skip t.skip.val) after
  obtain ⟨mix,frob,endState⟩ := r.toFinishReads.live (I := I) (k := k) mid
  exact ⟨⟨first,skip,sc,mix,frob⟩,endState⟩

theorem Reads.replays (r : Reads g t b cipher)
    (first : Sequence.packet t g.ideal g.stamp g.pin b.initial)
    (pos : Live g (Bridge.resume g.table b.initial) (rounds g.stamp g.pin I k t.high)) :
    Replays I (Outer.Family.slice g.ideal (.inner g.stamp g.pin)) (t.plan I cipher) b.labels ∧
    Live g (finalCV g.table b) (k (planned t I cipher)) := by
  obtain ⟨played,live⟩ := r.live first pos
  obtain ⟨_,walk⟩ := g.walk
  exact ⟨played.replays walk (labeled g.start),live⟩

end Ironwood.Boundary.Simulator.Flow
