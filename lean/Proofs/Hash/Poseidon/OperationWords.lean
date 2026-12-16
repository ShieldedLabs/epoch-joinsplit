import Proofs.Hash.Poseidon.CallTrace

namespace Ironwood.R1CS.Circuit.JoinSplit.PoseidonProof
open PackedAdder Matrix PointFrame
local instance : NeZero RecoveryJoinSplit.baseModulus := ⟨by decide⟩

def Op.operandValue (o : Op) (vs : Array F) (j : Nat) : F := match o with
  | .square a => vs[a]!
  | .mul a b => if j=0 then vs[a]! else vs[b]!
  | .scale c a => if j=0 then c else vs[a]!
  | .linear _ a b c => if j=0 then vs[a]! else if j=1 then vs[b]! else vs[c]!
  | .add .. => 0

/-- Words and literal operands of one external instruction, including its
physical three-coordinate return when the instruction calls the MDS frame. -/
structure OperationWords (o : Op) (cur : Cursor) (values : Nat → F) (w : Nat → Bool) : Prop where
  source : ∀ j<o.kind.inputs, (o.source cur j).read w=(values j).val
  result : ∀ j<o.kind.outputs, Reads w (cur.pin+255*j) (o.kind.value values j)

theorem operationWords (o : Op) (cur : Cursor) (vs : Array F) {w} (external : o.isAddition=false)
    (indices : o.indices.all (·<cur.regs.size)) (before : Matches w cur.regs vs)
    (after : Matches w (o.results cur.pin) (o.eval vs)) : OperationWords o cur (o.operandValue vs) w := by
  have valid i (hi : i∈o.indices) : i<cur.regs.size := of_decide_eq_true (List.all_eq_true.mp indices _ hi)
  constructor
  · intro j hi
    cases o with
    | add => contradiction
    | square a => exact before.get (valid a (by simp [Op.indices]))
    | mul a b =>
      by_cases h : j=0
      · simpa only [Op.source,Op.operandValue,h,ite_true,Source.read] using before.get (valid a (by simp [Op.indices]))
      · simpa only [Op.source,Op.operandValue,ite_eq_right h,Source.read] using before.get (valid b (by simp [Op.indices]))
    | scale c a =>
      by_cases h : j=0
      · simp only [Op.source,Op.operandValue,h,ite_true,Source.read]
      · simpa only [Op.source,Op.operandValue,ite_eq_right h,Source.read] using before.get (valid a (by simp [Op.indices]))
    | linear m a b c =>
      by_cases h : j=0
      · simpa only [Op.source,Op.operandValue,h,ite_true,Source.read] using before.get (valid a (by simp [Op.indices]))
      · by_cases h' : j=1
        · simpa only [Op.source,Op.operandValue,ite_eq_right h,ite_eq_left h',Source.read] using before.get (valid b (by simp [Op.indices]))
        · simpa only [Op.source,Op.operandValue,ite_eq_right h,ite_eq_right h',Source.read] using before.get (valid c (by simp [Op.indices]))
  · intro j hj
    cases o with
    | add => contradiction
    | square a | mul a b | scale c a =>
      have id : j=0 := by change j<1 at hj;omega
      subst j
      exact after.get (i:=0) (by change 0<1;decide)
    | linear m a b c =>
      change j<3 at hj
      have port := after.get (i:=j) (by simpa [Op.results] using hj)
      have opts : j=0 ∨ j=1 ∨ j=2 := by omega
      rcases opts with rfl|rfl|rfl
      · exact port
      · exact port
      · exact port

end Ironwood.R1CS.Circuit.JoinSplit.PoseidonProof
