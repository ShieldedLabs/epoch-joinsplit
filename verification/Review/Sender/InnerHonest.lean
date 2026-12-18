import Review.Sender.InnerClear

/-! Both the clear transcript and the verifier plan come from the same
tape. No assumption about the distribution of accepted nonces is needed. -/
noncomputable section
namespace Review.InnerSender
open Drift Ironwood Boundary Inner InnerCheck Composition Check
open scoped Classical BigOperators
set_option synthInstance.maxSize 5000
set_option maxRecDepth 5000
set_option maxHeartbeats 350000

variable (I : Circuit) (bits : Bits) (t : InnerTape)

def initial := startSum t.high t.skip {zeroPads with skip := skipMessage I bits t.high}

def entry (y : State 0) :=
  startSwitch I y {zeroPads with a := (values I bits y).1, b := (values I bits y).2} t.mix

attribute [local irreducible] Sumcheck.rounds Frobenius.rounds
theorem assemble (m : Msg 21) (y : State 0) (s : Messages GF128 7)
    (sc : scRun I bits t 21 (initial I bits t) = (m,bits))
    (last : scEnd I bits t 21 (initial I bits t) m = y)
    (sw : swRun I bits t (Frobenius.pack gf128TraceBasis bits) 7 (entry I bits t y) =
      (s,Frobenius.pack gf128TraceBasis bits)) :
    t.clear I bits =
      ⟨skipMessage I bits t.high,m,(values I bits y).1,(values I bits y).2,s⟩ := by
  simp only [InnerTape.clear,InnerTape.proof,Ironwood.Inner.inner,Ironwood.Inner.protocol,
    Sumcheck.plain,Frobenius.protocol,Reduction.repack,Reduction.compose,Inner.run_bind t.oracle,
    Ironwood.Inner.packet,Ironwood.BinaryR1CS.skip,Sumcheck.init,Ironwood.BinaryR1CS.batch,Frobenius.enter,Inner.run]
  unfold scRun at sc
  unfold scEnd at last
  simp only [InnerTape.oracle,show gf128Grid.nodes = skipNodes from rfl]
  erw [sc,last]
  unfold swRun at sw
  erw [sw]
  dsimp only [InnerTape.unpack,values]
  rfl

theorem decrypt (a p : Pads) : (a.unmask p).unmask p = a := by
  rw [Scalars.unmask_comm,Scalars.unmask_comm a]
  exact Privacy.Bridge.cancel _ _

theorem honest (p : Pads) : Attempt.HonestInner I bits p (send I bits p) := by
  intro h msg plan ok
  refine ⟨replay I bits p h msg plan ok,?_⟩
  simp only [send,pass_bind,pass_pure,Prod.mk.injEq] at ok
  obtain ⟨⟨i,u⟩,_,⟨j,z⟩,_,sc,hsc,⟨k,r⟩,_,sw,hsw,rfl,rfl⟩ := ok
  let msg : InnerProof := ⟨zeroPads,labels i j sc.ids k sw.ids⟩
  let t : InnerTape := ⟨u,z,sc.coins,r,sw.coins,msg.label 30⟩
  refine ⟨t,rfl,?_⟩
  obtain ⟨clear,last⟩ := scCorrect I bits p h t _ _ _ _ _ _ hsc (fun _ _ => rfl)
  have frob := swCorrect I bits p h t _ _ _ _ _ _ hsw (fun _ _ => rfl)
  rw [decrypt] at clear last frob
  rw [assemble I bits t sc.clear (sc.last p) sw.clear clear last frob]

end Review.InnerSender
