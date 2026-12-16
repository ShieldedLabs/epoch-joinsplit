import Proofs.Hash.Poseidon.Arithmetic.Jobs

namespace Ironwood.R1CS.Circuit.JoinSplit.PoseidonProof
open RecoveryBlake2 PackedAdder PointFrame PermutationParent CompiledWitness TransferPrf Reduction

private theorem sourceKeep {src : Source} {cap : Nat} {w z : Nat → Bool} (h : ∀ p≤cap,z p=w p) (valid : SourceBound cap src) :
    src.read z=src.read w := by
  cases src with
  | literal _ => rfl
  | pin p =>
    have le : p+255≤cap+1 := of_decide_eq_true valid
    exact ResidueIdentity.preserveWord (fun i (hi : i<cap+1) => (h i (by omega)).symm) le

/-- Local zero-parity equations for one arithmetic child, from the constructed
parent register values and the canonical witness of the selected field backend. -/
theorem ArithmeticJob.copies {C s} {r : RoundBatch C s} {b : PermutationBatch r}
    (a : ArithmeticJob b) {ix xy W} (ok : a.check ix) (unit : W.bit 0 0=true)
    (rounds : r.Installed xy W) (parents : b.Installed xy W) {child}
    (made : ArithmeticWords a.selected.op.kind a.writer.member.group.body a.writer.chip (a.fields xy) child)
    (same : Same a.writer.member.group.body (a.writer.member.group.pinVal W a.inv) child) : a.Copies ix W := by
  obtain ⟨host,trace,keep⟩ := a.stream.trace rounds parents
  have vals := a.selected.proof trace
  simp only [ArithmeticJob.check,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨⟨_,argSpace⟩,outSpace⟩,retSpace⟩,inputChecks⟩,outputChecks⟩ := ok
  constructor
  · intro q k
    obtain ⟨srcSpace,checks⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp inputChecks q (List.mem_finRange _))
    apply NoteParent.copied (List.all_eq_true.mp checks k (List.mem_finRange _))
    have small : operandPin q.val+k.val≤64*a.writer.member.group.body.usedWords := by
      have := q.isLt;have := k.isLt;dsimp only [operandPin];omega
    have parentRead := (sourceKeep keep srcSpace).trans (vals.source q.val q.isLt)
    have physical := inputEval W unit a.stream.group a.stream.inv (a.selected.op.source a.selected.cur q.val) k
    exact (same _ small).trans ((readBit (made.inputs _ q.isLt) k.isLt).trans
      ((congrArg (fun n : Nat => n.testBit k.val) parentRead.symm).trans physical.symm))
  · intro q k
    apply NoteParent.copied (List.all_eq_true.mp (List.all_eq_true.mp outputChecks q (List.mem_finRange _)) k (List.mem_finRange _))
    have small : a.selected.cur.pin+255*q.val+k.val≤64*a.stream.group.body.usedWords := by have := q.isLt;have := k.isLt;omega
    have ret := (keep _ small).trans (readBit (vals.result q.val q.isLt) k.isLt)
    have out := translateReturnBit (d:={a.writer.chip with body:=a.writer.member.group.body}) outSpace same (255*q.val+k.val)
    exact ret.trans ((PositionalPorts.evalForm W _ _ _).trans (out.trans (made.outputs _ q.isLt k))).symm

end Ironwood.R1CS.Circuit.JoinSplit.PoseidonProof
