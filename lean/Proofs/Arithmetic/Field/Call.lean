import Proofs.Arithmetic.Field.Family
import Proofs.Hash.Poseidon.ChildPorts

namespace Ironwood.R1CS.Circuit.JoinSplit.PoseidonProof
open RecoveryBlake2 PackedAdder
local instance : NeZero RecoveryJoinSplit.baseModulus := ⟨by decide⟩

inductive Source where
  | pin (start : Nat)
  | literal (x : F)
  deriving Inhabited

def Source.refs (a : ChildUse) (s : Source) (k : Nat) := match s with
  | .pin p => wire a.parent a.parentIndex (p+k)
  | .literal x => constant (x.val.testBit k)

def Source.read (s : Source) (w : Nat → Bool) : Nat := match s with
  | .pin p => natAt w p | .literal x => x.val

def ChildUse.typedAt (a : ChildUse) (k : Arithmetic) (arg : Nat → Source) (out : Nat → Nat) :=
  (a.site.args.size == 255*k.inputs && a.site.retBits == 255*k.outputs) &&
  (List.range k.inputs).all (fun j => (List.range 255).all (fun i =>
    a.source (255*j+i) == (arg j).refs a i)) &&
  (List.range k.outputs).all (fun j => (List.range 255).all (fun i =>
    a.result (255*j+i) == wire a.child a.childIndex (out j+i)))

def ChildUse.typed (a : ChildUse) (k : Arithmetic) (arg : Nat → Source) := a.typedAt k arg k.output

private theorem word_eq {w : Nat → Bool} {off n : Nat} (small : n < 2^255)
    (bits : ∀ i < 255, w (off+i) = n.testBit i) : natAt w off = n := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [natAt,Canonical.value,BitVec.testBit_toNat]
  by_cases hi : i<255
  · rw [decode_bit _ _ hi]
    simpa only [consecutive,parity,Bool.xor_false] using bits i hi
  · rw [BitVec.getLsbD_of_ge _ _ (by omega),
      Nat.testBit_lt_two_pow (small.trans_le (Nat.pow_le_pow_right (by decide) (by omega)))]

private theorem nat_bit (w : Nat → Bool) (off i : Nat) (hi : i<255) :
    (natAt w off).testBit i = w (off+i) := by
  simp only [natAt,Canonical.value,BitVec.testBit_toNat,decode_bit _ _ hi,consecutive,parity,Bool.xor_false]

theorem arithmeticOperandAt {C : ChipCircuit} {pub : Witness C.publicWords} {W : Witness C.numWords}
    (sat : C.Satisfies pub W) {a : ChildUse} {ix : PortIndex} (wires : a.check C ix) {k : Arithmetic}
    {arg : Nat → Source} {out : Nat → Nat} (typed : a.typedAt k arg out) {j : Nat} (hj : j < k.inputs) :
    natAt (a.child.pinVal W a.childIndex) (operandPin j) = (arg j).read (a.parent.pinVal W a.parentIndex) := by
  simp only [ChildUse.typedAt,Bool.and_eq_true,beq_iff_eq] at typed
  obtain ⟨⟨⟨size,_⟩,inputs⟩,_⟩ := typed
  have bits (i : Nat) (hi : i<255) := arithmeticInput sat wires (i := 255*j+i) (by omega)
  have actual (i : Nat) (hi : i<255) :
      a.child.pinVal W a.childIndex (operandPin j+i) = eval W ((arg j).refs a i) := by
    have b := bits i hi
    rw [beq_iff_eq.mp (List.all_eq_true.mp (List.all_eq_true.mp inputs j (List.mem_range.mpr hj)) i (List.mem_range.mpr hi))] at b
    simpa [operandPin,Nat.add_assoc] using b
  cases src : arg j with
  | pin p =>
    apply word_eq (n := natAt (a.parent.pinVal W a.parentIndex) p) ((Canonical.value _ _).isLt)
    intro i hi
    have h := actual i hi
    rw [src] at h
    simpa [Source.read,Source.refs,wire,eval,ChipGroup.pinVal,nat_bit _ _ _ hi] using h
  | literal v =>
    apply word_eq (n := v.val) ((ZMod.val_lt v).trans (by decide))
    intro i hi
    have h := actual i hi
    rw [src] at h
    simpa only [Source.refs,Source.read,evalConst sat] using h

theorem arithmeticOperand {C : ChipCircuit} {pub : Witness C.publicWords} {W : Witness C.numWords}
    (sat : C.Satisfies pub W) {a : ChildUse} {ix : PortIndex} (wires : a.check C ix) {k : Arithmetic}
    {arg : Nat → Source} (typed : a.typed k arg) {j : Nat} (hj : j < k.inputs) :
    natAt (a.child.pinVal W a.childIndex) (operandPin j) = (arg j).read (a.parent.pinVal W a.parentIndex) :=
  arithmeticOperandAt sat wires typed hj

theorem arithmeticResultAt {C : ChipCircuit} {pub : Witness C.publicWords} {W : Witness C.numWords}
    (sat : C.Satisfies pub W) {a : ChildUse} {ix : PortIndex} (wires : a.check C ix) {k : Arithmetic}
    {arg : Nat → Source} {out : Nat → Nat} (typed : a.typedAt k arg out) {j : Nat} (hj : j < k.outputs) :
    natAt (a.parent.pinVal W a.parentIndex) (a.site.retPin+255*j) =
      natAt (a.child.pinVal W a.childIndex) (out j) := by
  simp only [ChildUse.typedAt,Bool.and_eq_true,beq_iff_eq] at typed
  obtain ⟨⟨⟨_,size⟩,_⟩,outputs⟩ := typed
  apply word_eq (n := natAt (a.child.pinVal W a.childIndex) (out j)) ((Canonical.value _ _).isLt)
  intro i hi
  have lane := arithmeticReturn sat wires (i := 255*j+i) (by omega)
  rw [beq_iff_eq.mp (List.all_eq_true.mp (List.all_eq_true.mp outputs j (List.mem_range.mpr hj)) i (List.mem_range.mpr hi))] at lane
  simpa only [nat_bit _ _ _ hi,Nat.add_assoc,wire,eval,ChipGroup.pinVal,Bool.xor_false] using lane

theorem arithmeticResult {C : ChipCircuit} {pub : Witness C.publicWords} {W : Witness C.numWords}
    (sat : C.Satisfies pub W) {a : ChildUse} {ix : PortIndex} (wires : a.check C ix) {k : Arithmetic}
    {arg : Nat → Source} (typed : a.typed k arg) {j : Nat} (hj : j < k.outputs) :
    natAt (a.parent.pinVal W a.parentIndex) (a.site.retPin+255*j) =
      natAt (a.child.pinVal W a.childIndex) (k.output j) :=
  arithmeticResultAt sat wires typed hj

theorem placedArithmeticAt {C : ChipCircuit} {pub : Witness C.publicWords} {W : Witness C.numWords}
    (sat : C.Satisfies pub W) {a : ChildUse}
    {ix : PortIndex} (wires : a.check C ix) {k : Arithmetic} {arg : Nat → Source} {out : Nat → Nat} (typed : a.typedAt k arg out)
    (family : ∀ j < k.outputs, natAt (a.child.pinVal W a.childIndex) (out j) =
      (k.value (fun i => (natAt (a.child.pinVal W a.childIndex) (operandPin i) : F)) j).val) {j : Nat} (hj : j < k.outputs) :
    natAt (a.parent.pinVal W a.parentIndex) (a.site.retPin+255*j) =
      (k.value (fun i => ((arg i).read (a.parent.pinVal W a.parentIndex) : F)) j).val := by
  have result := arithmeticResultAt sat wires typed hj
  rw [result,family _ hj]
  apply congrArg ZMod.val
  cases k <;> simp only [Arithmetic.value,Matrix.mulVec,dotProduct,Fin.sum_univ_three,Matrix.cons_val_zero,
      Matrix.cons_val_one]
  all_goals rw [arithmeticOperandAt sat wires typed (j := 0) (by simp [Arithmetic.inputs])]
  all_goals rw [arithmeticOperandAt sat wires typed (j := 1) (by simp [Arithmetic.inputs])]
  rw [arithmeticOperandAt sat wires typed (j := 2) (by simp [Arithmetic.inputs])]
theorem placedArithmetic {C : ChipCircuit} {pub : Witness C.publicWords} {W : Witness C.numWords}
    (sat : C.Satisfies pub W) (placed : checkFramePlacement C.numPackets 0 C.groups.toList) {a : ChildUse}
    (group : a.child ∈ C.groups.toList) (instanceBound : a.childIndex < a.child.invocations)
    {ix : PortIndex} (wires : a.check C ix) {k : Arithmetic} {arg : Nat → Source} (typed : a.typed k arg)
    (family : k.Spec a.child.body) {j : Nat} (hj : j < k.outputs) :
    natAt (a.parent.pinVal W a.parentIndex) (a.site.retPin+255*j) =
      (k.value (fun i => ((arg i).read (a.parent.pinVal W a.parentIndex) : F)) j).val :=
  placedArithmeticAt sat wires typed (family _ (C.frameHolds_of_checkedPlacement placed sat group instanceBound)
    sat.1.2.2.1) hj

/-- A field operation with an explicit physical return address. The contract
may use the placed and satisfying child invocations of this frame. -/
def Arithmetic.GlobalAt (k : Arithmetic) (C : ChipCircuit) (g : ChipGroup) (out : Nat → Nat) :=
  ∀ (inv : Nat), inv < g.invocations → ∀ {pub : Witness C.publicWords} {W : Witness C.numWords},
    C.Satisfies pub W → checkFramePlacement C.numPackets 0 C.groups.toList →
    ∀ j < k.outputs, natAt (g.pinVal W inv) (out j) = (k.value (fun i => (natAt (g.pinVal W inv) (operandPin i) : F)) j).val

theorem Arithmetic.globalOfLocal {k : Arithmetic} {C : ChipCircuit} {g : ChipGroup}
    (mem : g ∈ C.groups.toList) (localSpec : k.Spec g.body) : k.GlobalAt C g k.output := by
  intro inv active pub W sat layout
  exact localSpec _ (C.frameHolds_of_checkedPlacement layout sat mem active) sat.1.2.2.1

end Ironwood.R1CS.Circuit.JoinSplit.PoseidonProof
