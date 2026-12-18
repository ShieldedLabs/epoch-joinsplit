import Proofs.Hash.Poseidon.Arithmetic.Batch

namespace Ironwood.R1CS.Circuit.JoinSplit.PoseidonProof
open RecoveryBlake2 RecoveryJoinSplit TransferInputs TransferPrf CompiledWitness

def ArithmeticBatch.covers {C s} {r : RoundBatch C s} {b : PermutationBatch r} {ix} (p : ArithmeticBatch b ix)
    (uses : Array ChildUse) := p.count==uses.size && (List.finRange p.count).all fun i =>
  let a := p.job i
  match uses[i.val]? with
  | none => false
  | some use => a.writer.member.group.wordBase==use.child.wordBase && a.inv==use.childIndex &&
    a.stream.group.wordBase==use.parent.wordBase && a.stream.inv==use.parentIndex && a.selected.cur.pin==use.site.retPin

theorem ArithmeticBatch.covered {C s} {r : RoundBatch C s} {b : PermutationBatch r} {ix}
    (p : ArithmeticBatch b ix) {uses : Array ChildUse} (checked : p.covers uses) (j : Fin uses.size) :
    ∃ i : Fin p.count, i.val=j.val ∧ let a := p.job i; let use := uses[j.val]
      a.writer.member.group.wordBase=use.child.wordBase ∧ a.inv=use.childIndex ∧
      a.stream.group.wordBase=use.parent.wordBase ∧ a.stream.inv=use.parentIndex ∧ a.selected.cur.pin=use.site.retPin := by
  obtain ⟨size,all⟩ := Bool.and_eq_true_iff.mp checked
  let i : Fin p.count := ⟨j.val,by rw [eq_of_beq size];exact j.isLt⟩
  have h := List.all_eq_true.mp all i (List.mem_finRange _)
  simp only [i,Array.getElem?_eq_getElem j.isLt,Bool.and_eq_true,beq_iff_eq] at h
  exact ⟨i,rfl,h.1.1.1.1,h.1.1.1.2,h.1.1.2,h.1.2,h.2⟩

end Ironwood.R1CS.Circuit.JoinSplit.PoseidonProof
