import Proofs.Arithmetic.Field.CanonicalWitness

namespace Ironwood.R1CS.Circuit.JoinSplit.Reduction
open PackedAdder
set_option maxRecDepth 8192
set_option exponentiation.threshold 1024

theorem pin_grows (ops : List Op) (s : Cursor) : s.pin ≤ (finish ops s).pin := by
  induction ops generalizing s with
  | nil => exact Nat.le_refl _
  | cons o os ih => exact (Nat.le_add_right _ (s.cost o)).trans (ih (s.next o))

private theorem sameBus {w v : Nat → Bool} {limit start width : Nat}
    (h : Agree limit w v) (fits : start+width ≤ limit) :
    decode w (consecutive start) width = decode v (consecutive start) width := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [decode_bit _ _ hi,consecutive,parity,Bool.xor_false,h (start+i) (by omega)]

private def initial (w : Nat → Bool) (q r : Nat) := install (install w 513 q) 771 r

private theorem initAux (w : Nat → Bool) (q r : Nat) (hq : q < 2^258) (hr : r < 2^255)
    (z : Nat → Bool) (ag : Agree 1029 (initial w q r) z) :
    Agree 513 w z ∧ quotient z = q ∧ remainder z = r ∧ ∀ i < 3, z (1026+i) = false := by
  have qbus : Agree 771 (install w 513 q) z :=
    agree_trans (install_keep _ 771 r) (agree_lower ag (by decide))
  refine ⟨agree_trans (install_keep w 513 q) (agree_lower qbus (by decide)),?_,?_,?_⟩
  · unfold quotient
    rw [installed (p := 513) (n := 258) qbus,BitVec.toNat_ofNat,Nat.mod_eq_of_lt hq]
  · unfold remainder
    rw [installed (p := 771) (n := 255) (agree_lower ag (by decide)),BitVec.toNat_ofNat,Nat.mod_eq_of_lt hr]
  · intro i hi
    rw [← ag _ (by omega)]
    simp only [initial,install,show ¬1026+i < 771 by omega,↓reduceIte]
    exact Nat.testBit_lt_two_pow (hr.trans_le (Nat.pow_le_pow_right (by decide) (by omega)))

private theorem initStable {d : ChipDef} {p} (cs : Checks d p) (w : Nat → Bool) (one : w 0 = true)
    {q r} (hq : q < 2^258) (hr : r < 2^255) (z : Nat → Bool) (ag : Agree start.pin (initial w q r) z) :
    Valid start z q r ∧ PrefixHolds d.body z start.gate := by
  obtain ⟨inp,qv,rv,top⟩ := initAux w q r hq hr z ag
  refine ⟨qv ▸ rv ▸ start_valid z,?_⟩
  have unit := (inp 0 (by decide)).symm.trans one
  intro i hi
  have lt : i < 3 := hi
  apply (gateAt_iff (List.all_eq_true.mp cs.top ⟨i,lt⟩ (List.mem_finRange _)) z).mpr
  simp [parity,unit,top i lt]

private theorem finalGates {d : ChipDef} {p q r} (cs : Checks d p)
    (s : Cursor) (hs : s = endState p) (w : Nat → Bool) (unit : w 0 = true)
    (prefixOk : PrefixHolds d.body w s.gate) (result : Denotes (lastReg s) w q r)
    (div : dividend w = p*q+r) (remEq : remainder w = r) (hr : r < p) (pmax : p ≤ 2^255)
    (sum : decode w (consecutive s.pin) 256 = BitVec.ofNat 256 (r+(2^255-p))) : d.body.LocalHolds w := by
  have coeff : (lastReg s).val q r = p*q+r := by simp [Reg.val,hs,cs.coeff,Linear.eval]
  intro i
  change HoldsAt d.body w i.val
  by_cases earlier : i.val < s.gate
  · exact prefixOk _ earlier
  by_cases inside : i.val < s.gate+513
  · let k : Fin 513 := ⟨i.val-s.gate,by omega⟩
    have h := List.all_eq_true.mp cs.reconstruction k (List.mem_finRange _)
    change gateAt d.body ((endState p).gate+k.val) [0] (padded 1 512 k.val ++ (lastReg (endState p)).bit k.val) [] = true at h
    rw [← hs] at h
    have whereAt : i.val = s.gate+k.val := by dsimp [k];omega
    rw [whereAt]
    apply (gateAt_iff h w).mpr
    have cancel (xs ys : List Nat) : parity w (xs++ys) = (parity w xs ^^ parity w ys) := by
      induction xs with
      | nil => simp [parity]
      | cons head _ ih => simp [parity,ih]
    simp only [cancel,wide_bit,result k.val,coeff,div,Bool.xor_self,parity,Bool.and_false]
  by_cases range : i.val < s.gate+770
  · have canon := cs.canon
    rw [← hs] at canon
    have h := Canonical.honestGates w canon unit r remEq hr pmax sum (i.val-(s.gate+513)) (by omega)
    rwa [show s.gate+513+(i.val-(s.gate+513)) = i.val by omega] at h
  · have ix : i.val-(s.gate+770) < 64*d.body.packets-(s.gate+770) := by have := i.isLt;omega
    have pad := cs.pad
    unfold padding at pad
    rw [← hs] at pad
    have h := List.all_eq_true.mp pad _ (List.mem_range.mpr ix)
    rw [show s.gate+770+(i.val-(s.gate+770)) = i.val by omega] at h
    exact (gateAt_iff h w).mpr rfl

/-- Every assignment of the 512-bit input extends to a packed satisfying
reducer assignment returning its Euclidean quotient and remainder. -/
private theorem completeFromTrace {d : ChipDef} {p} (cs : Checks d p)
    (ops : List Op) (s : Cursor) (finished : s = finish ops start)
    (selected : s = endState p) (opsOK : checkOps d.body ops start) (lower : 2^254 ≤ p) (upper : p ≤ 2^255)
    (w : Nat → Bool) (unit : w 0 = true) :
    ∃ z, Agree 513 w z ∧ d.body.LocalHolds z ∧ quotient z = dividend w / p ∧ remainder z = dividend w % p := by
  let q := dividend w / p
  let r := dividend w % p
  have pos : 0 < p := by omega
  have hq : q < 2^258 := by
    apply (Nat.div_lt_iff_lt_mul pos).mpr
    exact (decode w (consecutive 1) 512).isLt.trans_le (show 2^512 ≤ 2^258*p by
      calc (2:Nat)^512 = 2^258*2^254 := by decide
           _ ≤ 2^258*p := Nat.mul_le_mul_left _ lower)
  have hr : r < p := Nat.mod_lt _ pos
  have hr' := hr.trans_le upper
  let u := initial w q r
  have one : u 0 = true := by simp [u,initial,install,unit]
  obtain ⟨v,keep,stable⟩ := extend_ops hq hr' ops start u one (by decide) opsOK
    (initStable cs w unit hq hr')
  rw [← finished] at stable
  let z := install v s.pin (r+(2^255-p))
  have ag : Agree s.pin v z := install_keep v s.pin _
  have bound : 1029 ≤ s.pin := finished ▸ pin_grows ops start
  have stored : Agree 1029 u z := agree_trans keep (agree_lower ag bound)
  obtain ⟨inputs,qv,rv,_⟩ := initAux w q r hq hr' z stored
  obtain ⟨reg,before⟩ := stable z ag
  refine ⟨z,inputs,?_,qv,rv⟩
  have mem : lastReg s ∈ s.regs := selected ▸ final_member p
  apply finalGates cs s selected z ((inputs 0 (by decide)).symm.trans unit) before (reg _ mem)
    _ rv hr upper (installed (w := v) (fun _ _ => rfl))
  have same := congrArg BitVec.toNat (sameBus (start := 1) (width := 512) inputs (by decide))
  change dividend w = dividend z at same
  rw [← same]
  exact (Nat.div_add_mod (dividend w) p |>.symm)

/-- Every assignment of the 512-bit input extends to a satisfying packed
reducer witness returning the ordinary Euclidean quotient and remainder. -/
theorem complete {d : ChipDef} {p} (checked : check d p) (lower : 2^254 ≤ p) (upper : p ≤ 2^255)
    (w : Nat → Bool) (unit : w 0 = true) :
    ∃ z, Agree 513 w z ∧ d.body.LocalHolds z ∧ quotient z = dividend w / p ∧ remainder z = dividend w % p :=
  completeFromTrace (checks checked) (recipe p) (endState p) rfl rfl (checks checked).ops lower upper w unit

end Ironwood.R1CS.Circuit.JoinSplit.Reduction
