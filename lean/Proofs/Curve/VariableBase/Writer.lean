import Proofs.Curve.VariableBase.Entries

namespace Ironwood.R1CS.Circuit.JoinSplit.VariableBase.GLV
open PackedAdder PointFrame PositionalPorts PoseidonProof RecoveryJoinSplit Reduction FieldTrace
open RecoveryJoinSplit.PallasGroup (G forget)
open RecoveryJoinSplit.PallasGroup.ScalarSplit (image)
open RecoveryJoinSplit.PointAddition (coordinates)
local instance : NeZero baseModulus := ⟨by decide⟩
local instance : Fact baseModulus.Prime := ⟨Tangent.basePrime⟩
set_option maxRecDepth 8192
set_option maxHeartbeats 600000

def variableRun (b : ChipBody) := Four.hintGates b && negations b && tableRun b &&
  Forward.check b 16380 110483 3825 && Four.checkEquality b 20205 &&
  (List.range (64*b.packets-20715)).all (fun i => gateAt b (20715+i) [] [] [])

structure Complete (b d : ChipBody) (w v : Nat → Bool) (p : G) (parent split : Nat → Bool)
    (digit : Fin 65 → Nat → Bool) : Prop extends Ready d w v p parent split digit where
  sat : b.LocalHolds parent
  entries : Entries p ((natAt w 511:Int) • p) 8 parent
  imageSq : Reads parent 110228 (XX (image p))
  result : PointAt parent 114308 (forget (FourWindows.correction p (-((natAt w 511:Int) • p)) parent))

theorem Ready.lastPoint {d w v p z split digit} (r : Ready d w v p z split digit) :
    PointAt z 109718 (forget (FourWindows.correction p (-((natAt w 511:Int) • p)) z)) := by
  rw [←r.equality]
  intro k
  have read := r.accumulator 63 k.val k.isLt
  simp only [packed,dite_eq_left k.isLt] at read
  exact read

theorem Ready.finish {b d w v p old split digit} (r : Ready d w v p old split digit)
    (inputs : Input p ((natAt w 511:Int) • p) w) (schedule : variableRun b) :
    ∃ z, Complete b d w v p z split digit := by
  simp only [variableRun,Four.checkEquality,Bool.and_eq_true,and_assoc] at schedule
  obtain ⟨hint,neg,table,forward,eqX,eqY,pad⟩ := schedule
  let q := (natAt w 511:Int) • p
  let result := FourWindows.correction p (-q) old
  have initial := entriesTrace inputs hint neg table 8 (by decide)
  have data : Trace b 1276 110228 16380 w (fun z => Entries p q 8 z ∧
      ∀ k, 27599 ≤ k → k<110228 → old k=z k) := by
    obtain ⟨u,ku,early⟩ := initial
    let patch (i : Nat) := if i<27599 then u i else old i
    refine ⟨patch,fun i hi => (ku i hi).trans (ite_eq_left (by omega : i<27599)).symm,fun z ext => ?_⟩
    have earlier : Agree 27599 u z := fun k hk => (ite_eq_left hk).symm.trans (ext k (by omega))
    obtain ⟨gates,facts⟩ := early z earlier
    exact ⟨gates,facts,fun k lo hi => (ite_eq_right (by omega : ¬k<27599)).symm.trans (ext k hi)⟩
  have fp := takeField data (by decide) (XX (image p))
  have picks := takeMux fp (by decide) forward
  obtain ⟨z,keep,tail⟩ := takePoint picks (by decide) result
  obtain ⟨prior,⟨⟨entries,sameBits⟩,sq⟩,out⟩ := tail z (fun _ _ => rfl)
  have done := r.changePins entries sameBits keep
  have eq : result=FourWindows.correction p (-q) z := by
    unfold result FourWindows.correction
    rw [sameBits 27664 (by decide) (by decide),sameBits 27730 (by decide) (by decide),
      sameBits 27796 (by decide) (by decide),sameBits 27862 (by decide) (by decide)]
  rw [eq] at out
  have x := equalWhen_complete eqX (w:=z) (fun _ => (same done.lastPoint.reads.1 out.1).mpr rfl)
  have y := equalWhen_complete eqY (w:=z) (fun _ => (same done.lastPoint.reads.2 out.2).mpr rfl)
  refine ⟨z,done,?_,entries,sq,Coords.consecutive.mp out⟩
  intro i
  by_cases lo : i.val<20205
  · exact prior i.val lo
  by_cases mid : i.val<20460
  · exact (show 20205+(i.val-20205)=i.val by omega) ▸ x _ (by omega)
  by_cases high : i.val<20715
  · exact (show 20205+255+(i.val-20460)=i.val by omega) ▸ y _ (by omega)
  have g := List.all_eq_true.mp pad (i.val-20715) (List.mem_range.mpr (by have := i.isLt;omega))
  rw [show 20715+(i.val-20715)=i.val by omega] at g
  exact (gateAt_iff g z).mpr rfl

end Ironwood.R1CS.Circuit.JoinSplit.VariableBase.GLV
