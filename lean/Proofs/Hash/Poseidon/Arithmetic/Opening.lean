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

def ArithmeticBatch.extendOpening? {C s} {r : RoundBatch C s} {b : PermutationBatch r} {arithmeticIx}
    (q : ArithmeticBatch b arithmeticIx) (m : Members C) {hash ports constants}
    {path : Path.CertifiedPaths C m.groups hash ports constants} {prf} {note : GroupMember C}
    {nd kd cm l ix slots idx} (move : OpeningMotion path prf note.group nd kd cm l ix slots idx) :
    Option (PLift (∀ {st t old}, transferRules Orchard.parameters st t →
      OpeningWitness path prf note.group nd kd cm l ix slots idx st t old → r.Installed (nullifierInputs t) old →
      b.Installed (nullifierInputs t) old → ∃ W, OpeningWitness path prf note.group nd kd cm l ix slots idx st t W ∧
        r.Installed (nullifierInputs t) W ∧ b.Installed (nullifierInputs t) W ∧ q.Installed (nullifierInputs t) W ∧ q.Keep old W)) := do
  if ck : checkWords C.numWords C.publicWords C.groups.toList ∧ (List.finRange q.count).all (fun i =>
      (openingGroups path prf note.group).all (fun g => (q.job i).writer.member.group.wordBase != g.wordBase))=true then
    return ⟨by
      intro st t old valid opening rounds parents
      obtain ⟨W,pu,rs,ps,children,keep⟩ := q.install opening.1.rest.publicBytes ck.1 rounds parents
      have stays (g) (hm : g∈openingGroups path prf note.group) : Preserved old W g := fun j active =>
        keep g (openingMember m path prf note hm) j active (fun i eqn => (bne_iff_ne.mp
          (List.all_eq_true.mp (List.all_eq_true.mp ck.2 i (List.mem_finRange _)) g hm)) (congrArg Prod.fst eqn))
      exact ⟨W,move valid opening pu stays,rs,ps,children,keep⟩⟩
  else none

end Ironwood.R1CS.Circuit.JoinSplit.PoseidonProof
