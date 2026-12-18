import Boundary.InnerRounds

/-! The adversary supplies masked scalars and 31 trial identifiers.
Neither the coefficients nor any challenge is supplied. -/
noncomputable section
namespace Ironwood.Boundary
open Drift Ironwood.Inner Ironwood.Composition Check InnerCheck
open scoped Classical
set_option maxHeartbeats 650000
set_option maxRecDepth 6500
set_option synthInstance.maxSize 5000

structure InnerProof where
  cipher : Pads
  trials : Vector Label 31

namespace InnerProof
variable (m : InnerProof)

/-- Separate trial positions even when their nonce and history coincide. -/
def label (i : Fin 31) : Label :=
  -- Prefix the history with the step number so different steps have distinct keys.
  let id := m.trials[i]
  (UInt64.ofNat i.val :: id.1,id.2)

/-- Trials run in wire order. Packet and skip come first, followed by
21 sumcheck rounds, one mix and seven Frobenius rounds. -/
def scLabel (i : Fin 21) := m.label ⟨2 + i.val,by omega⟩
def switchLabel (i : Fin 7) := m.label ⟨24 + i.val,by omega⟩
def labels := List.ofFn m.label

theorem schedule : m.labels = [m.label 0,m.label 1] ++
    (List.ofFn m.scLabel ++ [m.label 23]) ++ List.ofFn m.switchLabel := by rfl

theorem distinct : m.labels.Nodup := by
  apply List.Nodup.of_map (fun a : Label => a.1.headD 0)
  change (List.range 31).map UInt64.ofNat |>.Nodup
  decide

end InnerProof

def startSum (h : High GF128 10 4) (z : Skip) (c : Pads) : State 21 :=
  let point := packetPoint h
  -- The skip polynomial at z gives the initial sumcheck target.
  Sumcheck.start (((),point),z.val) point
    ((LaneSkip.proposed skipNodes c.skip).eval z.val)

theorem start_point (h : High GF128 10 4) (z : Skip) (c d : Pads) :
    (startSum h z c).y = (startSum h z d).y := by
  simp only [startSum,Sumcheck.start]

def startSwitch (I : Circuit) (x : State 0) (c : Pads) (r : Ironwood.BinaryR1CS.Mix GF128) :=
  Frobenius.start gf128TraceBasis (Ironwood.BinaryR1CS.transpose I skipNodes x (c.a,c.b) r)

def verifyInner (I : Circuit) (m : InnerProof) : Check Draw Plan := do
  let c := m.cipher
  let high ← packet.draw (m.label 0)
  let z ← (skip high c).draw (m.label 1)
  let clear := c.unmask
  let sc ← sumcheck 21 m.scLabel
    (fun w => startSum high z (clear w)) (fun w => (clear w).rounds)
    (fun w => start_point high z (clear w) (clear zeroPads))
  let r ← (mix sc.1 c).draw (m.label 23)
  let rho ← switch 7 m.switchLabel
    (fun w => startSwitch I (sc.1 w) (clear w) r) (fun w => (clear w).frob)
  let tape : InnerTape := ⟨high,z,sc.2,r,rho,m.label 30⟩
  pure (tape.plan I c)

section Proofs
variable (I : Circuit)
private abbrev skipPart := Ironwood.BinaryR1CS.skip I InnerTape.fixed gf128Grid.nodes (reply Unit GF128 N 10 4 closed)
private abbrev mixPart := Ironwood.BinaryR1CS.batch I InnerTape.fixed gf128Grid.nodes (reply Unit GF128 N 10 4 closed)
private abbrev sumPart := (Sumcheck.plain (InnerTape.src I) InnerTape.replies).compose (mixPart I)
private abbrev lastPart := Frobenius.protocol gf128TraceBasis InnerTape.fixed (Ironwood.BinaryR1CS.publicHolds I)
  InnerTape.switchOracle

/-- The same sublog works for every pad, including the one recovered
later by the extractor. No replay condition is imposed on the prover. -/
theorem inner_ok {l : History} {m : InnerProof} {plan : Plan}
    (ok : Pass l (verifyInner I m) plan) : Replays I l plan m.labels := by
  simp only [verifyInner,pass_bind,pass_pure] at ok
  obtain ⟨h,hh,z,hz,sc,hs,r,hr,rho,hρ,rfl⟩ := ok
  let t : InnerTape := ⟨h,z,sc.2,r,rho,m.label 30⟩
  let c := m.cipher
  apply Follows.replays _ m.distinct
  rw [m.schedule]
  have high := Ticket.follows _ _ hh t (fun _ => rfl)
    (fun _ y => ((),full gf128FriendlyPrefix (s := 10) (t := 4) y))
  have skipRun := Ticket.follows _ _ hz t (fun _ => rfl) (fun w u =>
    Ironwood.BinaryR1CS.advance (p := 17) (t := 4) gf128Grid.nodes
      (((),full gf128FriendlyPrefix h),(c.unmask w).skip) u.val)
  have introPart := high.bind (fun w x => (skipPart I).reduce x (c.unmask w).skip) skipRun
  obtain ⟨steps,last⟩ := sumcheck_ok I t _ _ _ _ hs (fun _ _ => rfl)
  have mixRun := Ticket.follows _ _ hr t (fun _ => rfl) (fun w y => Ironwood.BinaryR1CS.transpose I gf128Grid.nodes
    (sc.1 w) ((c.unmask w).a,(c.unmask w).b) y)
  have sw := switch_ok I t _ _ _ hρ (fun _ _ => rfl)
  rw [last] at mixRun sw
  have sum := steps.bind (fun w x =>
    (mixPart I).reduce x ((c.unmask w).a,(c.unmask w).b)) mixRun
  have first := introPart.bind (fun w x => (sumPart I).reduce x
    (((),(c.unmask w).rounds),(c.unmask w).a,(c.unmask w).b)) sum
  have finalPart := sw.bind (fun _ y => .done (Frobenius.result y)) (Follows.done _)
  rw [List.append_nil] at finalPart
  exact first.bind (fun w y => (lastPart I).reduce y (c.unmask w).frob) finalPart

end Proofs
end Ironwood.Boundary
