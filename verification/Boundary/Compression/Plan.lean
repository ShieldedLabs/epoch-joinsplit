import Boundary.Compression.Steps

/-! Assemble the response plan from the state of the inner selector.
The response family is only supplied when it is about to be queried. -/
noncomputable section
namespace Ironwood.Boundary.Simulator.Flow
open Drift Security FieldStream Ironwood.Composition Ironwood.Inner Ironwood.Privacy
open Sequence (State Msg FState)
open scoped Classical
set_option maxHeartbeats 1050000
set_option maxRecDepth 6000
set_option synthInstance.maxSize 5500

abbrev Draft := Attempts.Label → Plan
abbrev Skip := LaneSkip.Message GF128
abbrev Terminal := Pads → State 0

def draft (skip : Skip) (z : GF128) (msg sc : Msg 21) (ab : GF128 × GF128)
    (mix : Ironwood.BinaryR1CS.Mix GF128) (d : Drift.Binary.Functional Unit GF128 (N*128))
    (m rho : Messages GF128 7) : Draft :=
  fun origin =>
    ⟨Switch.coeff gf128TraceBasis d 7 rho,⟨z,sc,mix,rho⟩,
      ⟨skip,msg,ab.1,ab.2,m⟩,origin⟩

def planned (t : InnerTape) (I : Circuit) (c : Pads) : Draft :=
  fun origin => {t.plan I c with origin := origin}

def message (ab : GF128 × GF128) (w : Pads) := (ab.1+w.a,ab.2+w.b)

def finish (s : Online.Stamp) (p : Online.EntryPin) (I : Circuit) (k : Draft → Flow)
    (skip : Skip) (z : GF128) (x : Terminal) (msg sc : Msg 21) : Flow :=
  trial (stage := .mix) s p (by simp)
    (fun b w => .mix (x w) (message (pair b) w)) fun b mix =>
    let d := fun w => Ironwood.BinaryR1CS.transpose I gf128Grid.nodes (x w) (message (pair b) w) mix
    switch s p 7 (fun w => Frobenius.start gf128TraceBasis (d w)) Scalars.frob
      fun m rho => k (draft skip z msg sc (pair b) mix (d zeroPads) m rho)

def mixCV (f : Channel.Table) (blocks : Sequence.Blocks) :=
  tail f blocks.step 21 (Bridge.resume f blocks.skip)

def finalCV (f : Channel.Table) (blocks : Sequence.Blocks) :=
  tail f blocks.frob 7 (Bridge.resume f blocks.mix)

def last (t : InnerTape) (I : Circuit) (c : Pads) : Terminal :=
  fun w => t.terminal I (c.unmask w)

def coins (t : InnerTape) (c : Pads) :=
  t.sc 21 (t.start (c.unmask zeroPads)) (c.unmask zeroPads).rounds

variable {g : Context} {t : InnerTape} {I : Circuit} {k : Draft → Flow}
    {b : Sequence.Blocks} {cipher : Pads}

theorem draft_eq (t : InnerTape) (I : Circuit) (c : Pads) :
    draft c.skip t.skip.val c.rounds (coins t c) (c.a,c.b) t.mix
      (t.functional I (c.unmask zeroPads)) c.frob (t.rho 7) = planned t I c := by
  obtain ⟨coeff,cs⟩ := t.public_data I (c.unmask zeroPads) c
  funext origin
  change Plan.mk (t.plan I (c.unmask zeroPads)).coeff
    (t.plan I (c.unmask zeroPads)).coins c origin = _
  rw [coeff,cs]
  rfl

structure FinishReads (g : Context) (t : InnerTape) (b : Sequence.Blocks) (cipher : Pads) :
    Prop where
  head : b.mix.1 = mixCV g.table b
  input : pair b.mix = (cipher.a,cipher.b)
  fields : Accepted g b.mix .mix t.mix
  frob : SwitchReads g t b.frob 7 (Bridge.resume g.table b.mix) cipher.frob

theorem FinishReads.live (r : FinishReads g t b cipher)
    (pos : Live g (mixCV g.table b)
      (finish g.stamp g.pin I k cipher.skip t.skip.val (last t I cipher)
        cipher.rounds (coins t cipher))) :
    Receipt t g.ideal g.stamp g.pin b.mix (fun w => Sequence.mixing t I (cipher.unmask w)) ∧
    Sequence.frob t g.ideal g.stamp g.pin b.frob 7
      (fun w => Frobenius.start gf128TraceBasis (t.functional I (cipher.unmask w)))
      (fun w => (cipher.unmask w).frob) ∧
    Live g (finalCV g.table b) (k (planned t I cipher)) := by
  rw [← r.head,finish] at pos
  have pass := r.fields.mix (t := t) (last t I cipher) (message (pair b.mix))
  obtain ⟨mix,more⟩ := pos.trial r.fields.log pass
  rw [r.input] at mix more
  refine ⟨mix,?_⟩
  rw [← draft_eq]
  exact r.frob.live (fun w => Frobenius.start gf128TraceBasis (t.functional I (cipher.unmask w)))
    Scalars.frob (fun m rho => k (draft cipher.skip t.skip.val cipher.rounds (coins t cipher)
      (cipher.a,cipher.b) t.mix (t.functional I (cipher.unmask zeroPads)) m rho)) more

end Ironwood.Boundary.Simulator.Flow
