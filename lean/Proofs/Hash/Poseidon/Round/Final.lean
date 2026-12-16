import Proofs.Hash.Poseidon.Round.Batch

namespace Ironwood.R1CS.Circuit.JoinSplit.PoseidonProof
open CompiledWitness Matrix Reduction PackedAdder
local instance : NeZero RecoveryJoinSplit.baseModulus := ⟨by decide⟩
attribute [local irreducible] RecoveryJoinSplit.Orchard.parameters RecoveryJoinSplit.poseidon initial

private theorem finalRound (s : Schedule) (x y : F) (m : s.check RecoveryJoinSplit.Orchard.parameters) :
    ((s.round (Fin.last 63)).eval (Fin.last 63) (optimizedPrefix s (initial x y) 63 (by decide)) 0).val =
      (RecoveryJoinSplit.poseidon RecoveryJoinSplit.Orchard.parameters x y).val := by
  have step := congrFun (prefixNext s (initial x y) (Fin.last 63)) 0
  have compat (t : F) : ZMod.val t=(show RecoveryJoinSplit.Base from t).val := rfl
  exact (congrArg (fun t : F => ZMod.val t) (step.symm.trans (prefixResult m x y))).trans (compat _)

/-- The actual declared return of each last round on the combined assignment
is the independent Orchard nullifier permutation on its supplied two words. -/
theorem RoundBatch.Installed.final {C s} {b : RoundBatch C s} {xy W} (frames : b.Installed xy W)
    (model : s.check RecoveryJoinSplit.Orchard.parameters) (side : Fin 2) :
    let j := (side,Fin.last 63)
    let a := (b.frame j).site
    (outputWord a.definition (a.group.pinVal W a.instanceIndex) 0).toNat=
      (RecoveryJoinSplit.poseidon RecoveryJoinSplit.Orchard.parameters (xy side).1 (xy side).2).val := by
  let j : RoundIndex := (side,Fin.last 63)
  let a := (b.frame j).site
  obtain ⟨pins,values,keep⟩ := frames.registers j
  have ok := (b.frame j).bounds
  simp only [roundBounds,Bool.and_eq_true] at ok
  have back := translateOutput (d:={a.definition with body:=a.group.body}) ok.2 keep 0
  have out := values.1.outputs 0
  exact (congrArg BitVec.toNat back).trans (out.trans (finalRound s (xy side).1 (xy side).2 model))

end Ironwood.R1CS.Circuit.JoinSplit.PoseidonProof
