import Proofs.Arithmetic.Binary.PackedAdder
import Circuit.PastaResidues

/-! A word with cyclic or complemented final carry. Both implications are
proved from its physical packed gates, including the honest end-around carry. -/
namespace Ironwood.R1CS.Circuit.JoinSplit.ResidueCarry
open PackedAdder

def carry (x y r : BitVec k) (i : Nat) := (x.getLsbD i ^^ y.getLsbD i) ^^ r.getLsbD i
def flip (neg b : Bool) := neg ^^ b
def gate (x y r next : Bool) := ((x ^^ y) && (y ^^ r)) = (x ^^ next)

private theorem carryGate (x y r next : Bool) : gate x y r next ↔
    next = Bool.atLeastTwo x y ((x ^^ y) ^^ r) := by
  unfold gate
  cases x <;> cases y <;> cases r <;> cases next <;> decide

def WordHolds (neg : Bool) (x y r : BitVec k) := ∀ i < k,
  gate (x.getLsbD i) (y.getLsbD i) (r.getLsbD i)
    (if i+1 < k then carry x y r (i+1) else flip neg (carry x y r 0))

def Total (neg : Bool) (x y r : BitVec k) := ∃ c : Bool,
    x.toNat+y.toNat+c.toNat = r.toNat+2^k*(flip neg c).toNat

private theorem cancel (x y r c : Bool) :
    ((x ^^ y) ^^ r) = c ↔ r = (x ^^ (y ^^ c)) := by
  cases x <;> cases y <;> cases r <;> cases c <;> decide

/-- For a k-bit sum, the outgoing carry is the incoming carry for a cyclic
word, and its complement for a negacyclic word. -/
theorem word_iff (hk : 0 < k) (neg : Bool) (x y r : BitVec k) :
    WordHolds neg x y r ↔ Total neg x y r := by
  constructor
  · intro ok
    let c := carry x y r 0
    have carries (i : Nat) (h : i < k) : carry x y r i = BitVec.carry i x y c := by
      induction i with
      | zero => simp [c]
      | succ i ih =>
        have h := (carryGate ..).mp (ok i (by omega))
        simp only [show i+1 < k by omega,↓reduceIte] at h
        change carry x y r (i+1) = Bool.atLeastTwo _ _ (carry x y r i) at h
        rw [ih (by omega),←BitVec.carry_succ] at h
        exact h
    have last := (carryGate ..).mp (ok (k-1) (by omega))
    have endCarry : flip neg c = BitVec.carry k x y c := by
      have e : k-1+1 = k := by omega
      simp only [e,Nat.lt_irrefl,↓reduceIte] at last
      change flip neg c = Bool.atLeastTwo _ _ (carry x y r (k-1)) at last
      rw [carries (k-1) (by omega),←BitVec.carry_succ,e] at last
      exact last
    have sum : r = x+y+(BitVec.ofBool c).setWidth k := by
      apply BitVec.eq_of_getLsbD_eq
      intro i hi
      rw [BitVec.getLsbD_add_add_bool hi]
      exact (cancel ..).mp (carries i hi)
    refine ⟨c,?_⟩
    have eqn := congrArg BitVec.toNat sum
    simp only [BitVec.toNat_add,BitVec.toNat_setWidth,BitVec.toNat_ofBool,Nat.mod_add_mod,Nat.add_mod_mod] at eqn
    rw [BitVec.carry_width] at endCarry
    have pos := Nat.two_pow_pos k
    have bound := x.isLt
    have by' := y.isLt
    have cb : c.toNat ≤ 1 := by cases c <;> decide
    by_cases big : 2^k ≤ x.toNat+y.toNat+c.toNat
    · rw [decide_eq_true big] at endCarry
      rw [endCarry,Bool.toNat_true,Nat.mul_one]
      rw [Nat.mod_eq_sub_mod big,Nat.mod_eq_of_lt (by omega)] at eqn
      omega
    · rw [decide_eq_false big] at endCarry
      rw [endCarry,Bool.toNat_false,Nat.mul_zero,Nat.add_zero]
      rw [Nat.mod_eq_of_lt (by omega)] at eqn
      exact eqn.symm
  · rintro ⟨c,exactSum⟩
    have repr : r = x+y+(BitVec.ofBool c).setWidth k := by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add,BitVec.toNat_setWidth,BitVec.toNat_ofBool,Nat.mod_add_mod,Nat.add_mod_mod,
        exactSum,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt r.isLt]
    have carries (i : Nat) (hi : i < k) : carry x y r i = BitVec.carry i x y c := by
      apply (cancel ..).mpr
      rw [repr,BitVec.getLsbD_add_add_bool hi]
    have final : BitVec.carry k x y c = flip neg c := by
      rw [BitVec.carry_width,exactSum]
      cases b : flip neg c <;> simp [r.isLt,Nat.le_add_left]
    intro i hi
    apply (carryGate ..).mpr
    rw [←carry,carries i hi,←BitVec.carry_succ]
    by_cases after : i+1 < k
    · simp [after,carries _ after]
    · rw [ite_eq_right after,carries 0 hk,BitVec.carry_zero,show i+1=k by omega,final]

def checked (body : ChipBody) (e k : Nat) (neg : Bool) (x y r : PinWord) := (List.range k).all fun i =>
  let j := if i+1 < k then i+1 else 0
  let next := x j ++ y j ++ r j
  let next := if !(i+1 < k) && neg then 0::next else next
  gateAt body (e+i) (x i ++ y i) (y i ++ r i) (x i ++ next)

private theorem appendParity (w : Nat → Bool) (a b : List Nat) :
    parity w (a++b) = (parity w a ^^ parity w b) := by
  induction a with
  | nil => simp [parity]
  | cons a as ih => simp [parity,ih]

theorem packed_iff {body : ChipBody} {e k neg x y r} (ok : checked body e k neg x y r)
    (hk : 0 < k) (w : Nat → Bool) (unit : w 0 = true) :
    (∀ i < k, HoldsAt body w (e+i)) ↔ Total neg (decode w x k) (decode w y k) (decode w r k) := by
  rw [←word_iff hk]
  have lane (i : Nat) (hi : i < k) := gateAt_iff (List.all_eq_true.mp ok i (List.mem_range.mpr hi)) w
  apply forall_congr'; intro i
  apply forall_congr'; intro hi
  have l := lane i hi
  by_cases more : i+1 < k
  · cases neg <;> simpa only [gate,carry,flip,more,↓reduceIte,decide_true,Bool.not_true,Bool.false_and,
      Bool.false_eq_true,parity,unit,appendParity,decode_bit _ _ hi,decode_bit _ _ more,Bool.xor_assoc] using l
  · cases neg <;> simpa only [gate,carry,flip,more,↓reduceIte,decide_false,Bool.not_false,Bool.true_and,Bool.false_eq_true,
      Bool.false_xor,Bool.true_xor,parity,unit,appendParity,decode_bit _ _ hi,decode_bit _ _ hk,Bool.xor_assoc] using l

end Ironwood.R1CS.Circuit.JoinSplit.ResidueCarry
