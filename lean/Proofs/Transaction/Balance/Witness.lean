import Proofs.Transaction.Balance.Frame
import Proofs.Arithmetic.Reduction.WitnessTrace
import Spec.RecoveryJoinSplit

namespace Ironwood.R1CS.Circuit.JoinSplit
open PackedAdder Reduction RecoveryJoinSplit

/-- Exact empty tail of the three checked 66-bit adders. -/
def checkBalancePadding (b : ChipBody) :=
  (List.range (64*b.packets-198)).all fun j => gateAt b (198+j) [] [] []

private def netOperand : PinWord := fun i => [257+min i 63]

private theorem netValue (w : Nat → Bool) : decode w netOperand 66=(balanceInput w 257).signExtend 66 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [decode_bit _ _ hi,BitVec.getLsbD_signExtend]
  by_cases small : i<64
  · simp only [hi,decide_true,Bool.true_and,ite_eq_left small,balanceInput_bit _ _ _ small,netOperand,
      Nat.min_eq_left (by omega : i≤63),parity,Bool.xor_false]
  · simp only [hi,decide_true,Bool.true_and,ite_eq_right small,BitVec.msb_eq_getLsbD_last,
      balanceInput_bit _ _ _ (by decide : 63<64),netOperand,Nat.min_eq_right (by omega : 63≤i),parity,Bool.xor_false]

private def transferWord (t : Transfer) (s : Statement) : Nat → BitVec 64
  | 0 => (t.inputs 0).value
  | 1 => (t.inputs 1).value
  | 2 => (t.outputs 0).value
  | 3 => (t.outputs 1).value
  | _ => s.net

private def inputsForBalance (x : Nat → Word) (p : Nat) :=
  if p=0 then true else (x ((p-1)/64)).getLsbD ((p-1)%64)

private theorem amountIn {x w} (keep : Agree 321 (inputsForBalance x) w) (j : Fin 5) :
    balanceInput w (1+64*j.val)=x j.val := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [balanceInput_bit _ _ _ hi,←keep _ (by omega)]
  simp only [inputsForBalance,ite_eq_right (show ¬1+64*j.val+i=0 by omega),
    show 1+64*j.val+i-1=i+64*j.val by omega,Nat.add_mul_div_left _ _ (by decide : 0<64),
    Nat.div_eq_of_lt hi,Nat.zero_add,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hi]

/-- Executable pin assignment, including the two sums at unaligned offsets. -/
def balancePins (x : Nat → Word) : Nat → Bool :=
  let old := (x 0).zeroExtend 66+(x 1).zeroExtend 66
  let fresh := (x 2).zeroExtend 66+(x 3).zeroExtend 66
  let u := install (inputsForBalance x) 321 old.toNat
  let w := install u 387 fresh.toNat
  w

theorem balancePins_complete {b : ChipBody} (gates : checkBalanceBody b) (padding : checkBalancePadding b)
    (x : Nat → Word) (balanced : ((x 0).toNat : Int) + (x 1).toNat =
      ((x 2).toNat : Int) + (x 3).toNat + (x 4).toInt) :
    b.LocalHolds (balancePins x) ∧ balancePins x 0=true ∧
      ∀ j : Fin 5, balanceInput (balancePins x) (1+64*j.val)=x j.val := by
  let old := (x 0).zeroExtend 66+(x 1).zeroExtend 66
  let fresh := (x 2).zeroExtend 66+(x 3).zeroExtend 66
  let u := install (inputsForBalance x) 321 old.toNat
  let w := install u 387 fresh.toNat
  have ku : Agree 321 (inputsForBalance x) u := install_keep _ _ _
  have kw : Agree 387 u w := install_keep _ _ _
  have inputs := amountIn (x:=x) (agree_trans ku (agree_lower kw (by decide)))
  have a : balanceInput w 1=x 0 := inputs ⟨0,by decide⟩
  have b' : balanceInput w 65=x 1 := inputs ⟨1,by decide⟩
  have c : balanceInput w 129=x 2 := inputs ⟨2,by decide⟩
  have d : balanceInput w 193=x 3 := inputs ⟨3,by decide⟩
  have net : balanceInput w 257=(x 4) := inputs ⟨4,by decide⟩
  have oldW : decode w (consecutive 321) 66=old := (installed (p:=321) (n:=66) kw).trans (by simp)
  have newW : decode w (consecutive 387) 66=fresh := (installed (w:=u) (x:=fresh.toNat) (p:=387) (n:=66)
    (z:=w) (fun _ _ => rfl)).trans (by simp)
  have unit : w 0=true := rfl
  obtain ⟨⟨one,two⟩,three⟩ := (by simpa only [checkBalanceBody,Bool.and_eq_true] using gates)
  change checkAdder 65 b 0 (padded 1 64) (padded 65 64) (consecutive 321)=true at one
  change checkAdder 65 b 66 (padded 129 64) (padded 193 64) (consecutive 387)=true at two
  change checkAdder 65 b 132 (consecutive 387) netOperand (consecutive 321)=true at three
  have h1 := checkAdder_complete one unit (by simpa only [Nat.reduceAdd,decodePadded,oldW,balanceInput] using
    (show old=(balanceInput w 1).setWidth 66+(balanceInput w 65).setWidth 66 by rw [a,b']))
  have h2 := checkAdder_complete two unit (by simpa only [Nat.reduceAdd,decodePadded,newW,balanceInput] using
    (show fresh=(balanceInput w 129).setWidth 66+(balanceInput w 193).setWidth 66 by rw [c,d]))
  have conserved : old=fresh+(x 4).signExtend 66 := (addEquations_iff (by decide : 0<66) ..).mp
    ((balanceEquations_iff ..).mpr balanced)
  have h3 := checkAdder_complete three unit (by
    change decode w (consecutive 321) 66=decode w (consecutive 387) 66+decode w netOperand 66
    rw [oldW,newW,netValue,net]
    exact conserved)
  refine ⟨?_,unit,inputs⟩
  · intro e
    change HoldsAt b w e.val
    by_cases e1 : e.val<66
    · simpa only [Nat.zero_add] using h1 e.val e1
    by_cases e2 : e.val<132
    · exact (show 66+(e.val-66)=e.val by omega) ▸ h2 _ (by omega)
    by_cases e3 : e.val<198
    · exact (show 132+(e.val-132)=e.val by omega) ▸ h3 _ (by omega)
    have pad := List.all_eq_true.mp padding (e.val-198) (List.mem_range.mpr (by have := e.isLt;omega))
    rw [show 198+(e.val-198)=e.val by omega] at pad
    exact (gateAt_iff pad w).mpr rfl

/-- From an independently admitted transfer, construct the actual balance
frame, including its signed net, both private 66-bit sums and all padding. -/
theorem transferBalance_complete {b : ChipBody} (gates : checkBalanceBody b) (padding : checkBalancePadding b)
    {s : Statement} {t : Transfer} {p : RecoveryJoinSplit.Parameters} (opening : transferRules p s t) :
    ∃ w, b.LocalHolds w ∧ w 0=true ∧
      (∀ j : Fin 2, balanceInput w (1+64*j.val)=(t.inputs j).value ∧
        balanceInput w (129+64*j.val)=(t.outputs j).value) ∧ balanceInput w 257=s.net := by
  obtain ⟨sat,unit,inputs⟩ := balancePins_complete gates padding (transferWord t s) opening.2.1
  refine ⟨_,sat,unit,?_,inputs ⟨4,by decide⟩⟩
  intro j
  rcases (show j=0 ∨ j=1 by omega) with rfl|rfl
  · simpa [transferWord] using And.intro (inputs ⟨0,by decide⟩) (inputs ⟨2,by decide⟩)
  · simpa [transferWord] using And.intro (inputs ⟨1,by decide⟩) (inputs ⟨3,by decide⟩)

end Ironwood.R1CS.Circuit.JoinSplit
