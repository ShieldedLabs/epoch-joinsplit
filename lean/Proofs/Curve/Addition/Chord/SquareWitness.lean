import Proofs.Curve.Addition.Chord.SlopeWitness
import Proofs.Arithmetic.Residues.Product
import Proofs.Arithmetic.Residues.Witness.Division

namespace Ironwood.R1CS.Circuit.JoinSplit.ChordFrame
open PackedAdder Reduction ResidueIdentity ResidueFold PointFrame
open RecoveryJoinSplit.PointAddition (F)
set_option maxRecDepth 10000
local instance : NeZero RecoveryJoinSplit.baseModulus := ⟨by decide⟩

structure SquareConstructor (b : ChipBody) (l : FormulaLayout) : Type where
  ordered : 3574≤l.start
  beforeGate : 2300≤l.gate
  run : ∀ (w : Nat → Bool) (s : F), w 0=true → Reads w 2808 s →
    ∃ v, Agree 3574 w v ∧ ∀ z, Agree l.start v z →
      Segment b z 2300 l.gate ∧ Reads z l.square (s*s)

def externalSquareWriter (b : ChipBody) (l : FormulaLayout) : Option (SquareConstructor b l) := do
  if shape : l.square=3574 ∧ l.start=3829 ∧ l.gate=2300 then
    return ⟨by omega,by omega,by
      intro w s _ _
      let v := install w 3574 (s*s).val
      exact ⟨v,install_keep w 3574 (s*s).val,fun z ext => ⟨fun i lo hi => by omega,
        shape.1 ▸ installField (s*s) (shape.2.1 ▸ ext)⟩⟩⟩
  else none

private theorem castStop {b : ChipBody} {P Q : ResidueIdentity.Condition} {a a' : Address}
    (eqn : a=a') (block : Block b a P Q) : (eqn ▸ block : Block b a' P Q).stop=block.stop := by
  cases eqn;rfl

def embeddedSquareWriter (b : ChipBody) (l : FormulaLayout) (sched : Schedule) : Option (SquareConstructor b l) := do
  let block ← fieldBlocks b l.squareLeaf sched
  if shape : l.square=3829 ∧ sched.canonicalGate=2300 ∧ sched.canonicalPin=4084 ∧
      block.stop.1=l.gate ∧ block.stop.2=l.start ∧ 2300≤l.gate ∧ 3574≤l.start then
    return ⟨shape.2.2.2.2.2.2,shape.2.2.2.2.2.1,by
      intro w s one input
      have start : (sched.canonicalGate,sched.canonicalPin)=(2300,3574+510) := by rw [shape.2.1,shape.2.2.1]
      let c : Block b (2300,3574+510) l.squareLeaf.validInput (fun _ => True) := start ▸ block
      have endl : c.stop=block.stop := castStop start block
      have qp : l.squareLeaf.quotient=⟨3574,255⟩ := by simp [FormulaLayout.squareLeaf,shape.1]
      have rp : l.squareLeaf.remainder=⟨3574+255,255⟩ := by simp [FormulaLayout.squareLeaf,shape.1]
      have prod (z : Nat → Bool) (ext : Agree 3574 w z) : l.squareLeaf.lhs z=s.val*s.val := by
        have val : ResidueSplit.word w 2808 255=s.val := input
        simp only [FormulaLayout.squareLeaf,Leaf.lhs,Product.value,linearValue,List.map_nil,List.sum_nil,Nat.add_zero,Span.read,
          preserveWord ext (by decide : 2808+255≤3574),val]
      have fits := (PastaResidues.pairProductHonest s s).1
      obtain ⟨v,keep,done⟩ := divisionRegion c qp rp (by decide) w one _ prod fits
      refine ⟨v,keep,fun z ext => ?_⟩
      have ends : c.stop.2=l.start := endl ▸ shape.2.2.2.2.1
      obtain ⟨gates,_,square⟩ := done z (ends ▸ ext)
      have endg : c.stop.1=l.gate := endl ▸ shape.2.2.2.1
      exact ⟨endg ▸ gates,by rw [shape.1];exact square⟩⟩
  else none

end Ironwood.R1CS.Circuit.JoinSplit.ChordFrame
