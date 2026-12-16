import Proofs.Curve.VariableBase.Loop.DoubleWriter

namespace Ironwood.R1CS.Circuit.JoinSplit.VariableBase.FourAdd
open PackedAdder Reduction PointFrame FieldTrace PoseidonProof ResidueIdentity ResidueFold
local instance : NeZero RecoveryJoinSplit.baseModulus := ⟨by decide⟩
set_option maxRecDepth 8192

def Square (b : ChipBody) (x pin gate stop finish : Nat) :=
  ∀ (w : Nat → Bool) (s : F), w 0=true → Reads w x s →
    ∃ v, Agree pin w v ∧ ∀ z, Agree stop v z → Segment b z gate finish ∧ Reads z (pin+255) (s*s)

private theorem castStop {b : ChipBody} {P Q : ResidueIdentity.Condition} {a a' : Address}
    (eqn : a=a') (block : Block b a P Q) : (eqn ▸ block : Block b a' P Q).stop=block.stop := by
  cases eqn;rfl

def square? (b : ChipBody) (x pin gate stop finish : Nat) (sched : ResidueIdentity.Schedule) :
    Option (PLift (Square b x pin gate stop finish)) := do
  let l := leaf x (pin+255)
  let block ← fieldBlocks b l sched
  if shape : sched.canonicalGate=gate ∧ sched.canonicalPin=pin+510 ∧
      block.stop.1=finish ∧ block.stop.2=stop ∧ 0<pin ∧ x+255≤pin then
    return ⟨by
      intro w s one input
      have start : (sched.canonicalGate,sched.canonicalPin)=(gate,pin+510) := by rw [shape.1,shape.2.1]
      let c : Block b (gate,pin+510) l.validInput (fun _ => True) := start ▸ block
      have endl : c.stop=block.stop := castStop start block
      have qp : l.quotient=⟨pin,255⟩ := by simp [l,leaf]
      have prod (z : Nat → Bool) (ext : Agree pin w z) : l.lhs z=s.val*s.val := by
        have val : ResidueSplit.word w x 255=s.val := input
        simp only [l,leaf,Leaf.lhs,Product.value,linearValue,List.map_nil,List.sum_nil,Nat.add_zero,Span.read,
          preserveWord ext shape.2.2.2.2.2,val]
      have fits := (PastaResidues.pairProductHonest s s).1
      obtain ⟨v,keep,done⟩ := divisionRegion c qp rfl shape.2.2.2.2.1 w one _ prod fits
      refine ⟨v,keep,fun z ext => ?_⟩
      have ends : c.stop.2=stop := endl ▸ shape.2.2.2.1
      obtain ⟨gates,_,square⟩ := done z (ends ▸ ext)
      have endg : c.stop.1=finish := endl ▸ shape.2.2.1
      exact ⟨endg ▸ gates,square⟩⟩
  else none

theorem takeSquare {b start pin gate stop finish x w I}
    (tr : Trace b start pin gate w I) (unit : w 0=true) (pos : 0<start) (order : start≤pin)
    (run : Square b x pin gate stop finish) (ends : pin≤stop)
    (s : F) (arg : ∀ z, I z → Reads z x s) :
    Trace b start stop finish w (fun z => I z ∧ Reads z (pin+255) (s*s)) := by
  obtain ⟨u,ku,old⟩ := tr
  obtain ⟨v,kv,next⟩ := run u s ((ku 0 pos).symm.trans unit) (arg u (old u (fun _ _ => rfl)).2)
  refine ⟨v,agree_trans ku (agree_lower kv order),fun z ext => ?_⟩
  obtain ⟨gates,facts⟩ := old z (agree_trans kv (agree_lower ext ends))
  obtain ⟨more,square⟩ := next z ext
  exact ⟨fun i hi => if low : i<gate then gates i low else more i (by omega) hi,facts,square⟩

end Ironwood.R1CS.Circuit.JoinSplit.VariableBase.FourAdd
