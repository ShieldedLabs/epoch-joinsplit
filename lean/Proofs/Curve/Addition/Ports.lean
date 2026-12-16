import Proofs.Curve.Addition.Chord.Calls
import Proofs.Hash.Sinsemilla.MessageChunks

namespace Ironwood.R1CS.Circuit.JoinSplit.PositionalPorts
open ParameterCheck PointFrame RecoveryBlake2 PoseidonProof PackedAdder
open RecoveryJoinSplit (Point baseModulus)
open RecoveryJoinSplit.PointAddition (coordinates)
set_option maxRecDepth 8192

/-- A caller's 510 consecutive return pins encode a particular curve point. -/
def PointAt (w : Nat → Bool) (pin : Nat) (p : Point) : Prop :=
  ∀ k : Fin 510, w (pin+k.val) = coordBit (coordinates p) k

theorem pointWordBit (p : Point) (k : Fin 510) : (pointWord p).testBit k.val = coordBit (coordinates p) k := by
  cases p with
  | identity =>
    change (0 : Nat).testBit k.val = if k.val<255 then (0 : Nat).testBit k.val else (0 : Nat).testBit (k.val-255)
    simp only [Nat.zero_testBit,ite_self]
  | affine x y =>
    change (x.val+(y.val <<< 255)).testBit k.val =
      if k.val<255 then x.val.testBit k.val else y.val.testBit (k.val-255)
    rw [Nat.shiftLeft_eq,Nat.add_comm,Nat.mul_comm y.val]
    exact Nat.testBit_two_pow_mul_add _ (x.isLt.trans (by decide : baseModulus < 2^255)) _

theorem readsOfBits {w : Nat → Bool} {pin : Nat} {f : F}
    (bits : ∀ i < 255, w (pin+i) = f.val.testBit i) : Reads w pin f := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [BitVec.testBit_toNat]
  by_cases hi : i<255
  · simp only [Canonical.value,decode_bit _ _ hi,consecutive,parity,Bool.xor_false,bits i hi]
  · have wide : f.val < 2^i := lt_of_lt_of_le (lt_trans f.isLt (by decide : baseModulus < 2^255))
        (Nat.pow_le_pow_right (by decide) (by omega))
    rw [BitVec.getLsbD_of_ge _ _ (by omega),Nat.testBit_lt_two_pow wide]

theorem PointAt.reads {w pin p} (h : PointAt w pin p) :
    Reads w pin (coordinates p).1 ∧ Reads w (pin+255) (coordinates p).2 := by
  constructor
  · apply readsOfBits
    intro i hi
    simpa only [coordBit,ite_eq_left hi] using h ⟨i,by omega⟩
  · apply readsOfBits
    intro i hi
    have b := h ⟨255+i,by omega⟩
    simpa [coordBit,Nat.add_assoc] using b

theorem evalForm {n} (W : Witness n) (g : ChipGroup) (inv : Nat) (xs : List Nat) :
    eval W (xs.map (g.pinRef inv)) = parity (g.pinVal W inv) xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons,eval,parity,ChipGroup.pinVal,ih]

/-- A whole joined chord with certified field arithmetic. Both argument
point encodings and its returned point live in the same caller invocation. -/
theorem chordSum {C : ChipCircuit} {pub : Witness C.publicWords} {W : Witness C.numWords}
    (sat : C.Satisfies pub W) (layout : checkFramePlacement C.numPackets 0 C.groups.toList)
    {ix acc entry use} (link : chord C ix acc entry use)
    (member : use.child ∈ C.groups.toList) (active : use.childIndex < use.child.invocations)
    {fieldIndex l} (fields : ChordFrame.Evidence C fieldIndex use.child use.childIndex l)
    {c} (control : ChordFrame.Controls.check c use.child.body) (slope : ChordFrame.slopeGates use.child.body c)
    (formula : l.check c use.child.body use.definition.output)
    {p q : Point} (hp : p.onCurve) (hq : q.onCurve)
    (left : PointAt (use.parent.pinVal W use.parentIndex) acc p)
    (right : PointAt (use.parent.pinVal W use.parentIndex) entry q) :
    PointAt (use.parent.pinVal W use.parentIndex) use.site.retPin (p.add q) := by
  have a : PointAt (use.child.pinVal W use.childIndex) 1 p := fun k =>
    (chordInputs sat link k).1.trans (left k)
  have b : PointAt (use.child.pinVal W use.childIndex) 511 q := fun k =>
    (chordInputs sat link k).2.trans (right k)
  have inputs : InputPoints (use.child.pinVal W use.childIndex) (coordinates p) (coordinates q) :=
    ⟨a.reads.1,a.reads.2,b.reads.1,b.reads.2⟩
  intro k
  have v := ChordFrame.placed sat layout member active fields control slope formula hp hq inputs k
  simp only [chord,Bool.and_eq_true,beq_iff_eq,and_assoc] at link
  have r := arithmeticReturn sat link.1 (i := k.val) (by rw [link.2.2.1]; exact k.isLt)
  rw [ChildUse.result,evalForm] at r
  exact r.trans v

end Ironwood.R1CS.Circuit.JoinSplit.PositionalPorts
