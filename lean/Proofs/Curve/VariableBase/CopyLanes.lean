import Proofs.Curve.VariableBase.Loop.Placement

namespace Ironwood.R1CS.Circuit.JoinSplit.VariableBase.GLV
open PointFrame PositionalPorts PoseidonProof RecoveryJoinSplit RecoveryBlake2 CompiledWitness FixedLookup
local instance : NeZero baseModulus := ⟨by decide⟩
set_option maxRecDepth 8192

theorem Loops.Placed.copies {C a} {p : @Loops C a} {W} (h : p.Placed W) (j : Iter) :
    (∀ k, let (d,s) := p.enter j k; Path.ZeroLane W (a.ops.ix (equation d s))) ∧
    (∀ k, let (d,s) := p.exit j k; Path.ZeroLane W (a.ops.ix (equation d s))) := by
  obtain ⟨u,v,step,parent,child⟩ := h.parents j
  have space := p.childSpace
  constructor
  · intro k
    apply NoteParent.copied (p.inputs j k)
    have agree := (child (1+k.val) (by omega)).trans
      ((step.args k).trans (parent _ (operandBound _ _)).symm)
    simpa only [Plan.enter,wire,eval,Bool.xor_false,ChipGroup.pinVal] using agree
  · intro k
    apply NoteParent.copied (p.outputs j k)
    have agree := (child (64636+k.val) (by omega)).trans
      ((step.returned k).trans (parent _ (by unfold resultPin; have := j.2.isLt; omega)).symm)
    simpa only [Plan.exit,wire,eval,Bool.xor_false,ChipGroup.pinVal] using agree.symm

namespace Products
variable {C g i r f ix} (u : @Site C g i r f ix)

def Site.Copies (W : Witness C.numWords) :=
  (∀ k : Fin 255, Path.ZeroLane W (ix (equation (f.member.group.pinRef u.inv (1+k.val))
    (r.source g.group i k.val)))) ∧
  (r.sq=false → ∀ k : Fin 255, Path.ZeroLane W (ix (equation (f.member.group.pinRef u.inv (256+k.val))
    (wire g.group i (r.second+k.val))))) ∧
  ∀ k : Fin 255, Path.ZeroLane W (ix (equation (g.group.pinRef i (r.result+k.val))
    (wire f.member.group u.inv (f.resultPin+k.val))))

theorem Site.copies {W} (h : u.Placed W) (unit : W.bit 0 0=true) : u.Copies W := by
  obtain ⟨w,x,y,c,vals,link,parent,child⟩ := h
  have ⟨l,s,out⟩ := busReads x y (x*(if r.sq then x else y))
  have space := u.space
  have inside := u.inside
  refine ⟨fun k => ?_,fun mul k => ?_,fun k => ?_⟩
  · apply NoteParent.copied (u.left k)
    have enough : 255 ≤ 64*f.member.group.body.usedWords := by split at space <;> omega
    have eq := (child (1+k.val) (by omega)).trans ((link.left k).trans (readBit l k.isLt))
    refine eq.trans ?_
    have first := vals.left
    unfold Call.source
    cases e : r.first with
    | none =>
      simp only [e] at first
      rw [first]
      exact (evalConstOfUnit unit _).symm
    | some a =>
      simp only [e,Option.getD_some] at first inside
      have v := (parent (a+k.val) (by omega)).trans (readBit first k.isLt)
      simpa only [wire,eval,Bool.xor_false,ChipGroup.pinVal] using v.symm
  · apply NoteParent.copied (u.right mul k)
    simp only [mul,Bool.false_eq_true,↓reduceIte] at space
    have v := (parent (r.second+k.val) (by omega)).trans (readBit vals.right k.isLt)
    have eq := (child (256+k.val) (by omega)).trans ((link.right mul k).trans (readBit s k.isLt))
    simpa only [wire,eval,Bool.xor_false,ChipGroup.pinVal] using eq.trans v.symm
  · apply NoteParent.copied (u.result k)
    have v := (parent (r.result+k.val) (by omega)).trans (readBit vals.out k.isLt)
    have eq := (child (f.resultPin+k.val) (by omega)).trans
      (((f.resultBit c k).symm.trans (link.output k)).trans (readBit out k.isLt))
    simpa only [wire,eval,Bool.xor_false,ChipGroup.pinVal] using v.trans eq.symm

end Products
end Ironwood.R1CS.Circuit.JoinSplit.VariableBase.GLV
