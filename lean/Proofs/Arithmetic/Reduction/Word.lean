import Proofs.Arithmetic.Field.Canonical
import Mathlib.Tactic.Ring

/-! Word operations for the checked Euclidean quotient reconstruction.
A register's declared integer is affine in its 258-bit quotient and 255-bit
remainder. Its bits can reuse any contiguous low prefix from another register. -/
namespace Ironwood.R1CS.Circuit.JoinSplit.Reduction
open PackedAdder

structure Linear where
  q : Nat := 0
  r : Nat := 0
  deriving Inhabited, DecidableEq

def Linear.eval (a : Linear) (q r : Nat) := a.q*q + a.r*r
def Linear.join (high low : Linear) (k : Nat) : Linear :=
  ⟨2^k*high.q+low.q,2^k*high.r+low.r⟩

theorem Linear.eval_join (hi lo : Linear) (q r k : Nat) :
    (hi.join lo k).eval q r = 2^k * hi.eval q r + lo.eval q r := by
  unfold Linear.eval Linear.join
  ring

structure Reg where
  coeff : Linear
  pins : Array (Option Nat)
  deriving Inhabited

def Reg.bit (b : Reg) (i : Nat) : List Nat := (b.pins[i]?.join).toList
def Reg.crop (b : Reg) (off : Nat) : PinWord := fun i => b.bit (off+i)
def Reg.val (b : Reg) (q r : Nat) := b.coeff.eval q r

/-- Includes all zero-extended bits. -/
def Denotes (b : Reg) (w : Nat → Bool) (q r : Nat) : Prop :=
  ∀ i, parity w (b.bit i) = (b.val q r).testBit i

theorem Reg.outside (b : Reg) (w : Nat → Bool) {i} (h : b.pins.size ≤ i) :
    parity w (b.bit i) = false := by simp [Reg.bit,Array.getElem?_eq_none h,parity]

theorem Denotes.read {b : Reg} {w q r} (h : Denotes b w q r) (off n : Nat) :
    decode w (b.crop off) n = BitVec.ofNat n (b.val q r / 2^off) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [decode_bit _ _ hi,BitVec.getLsbD_ofNat,decide_eq_true hi,Bool.true_and,
    Nat.testBit_div_two_pow,Nat.add_comm i off]
  exact h _

theorem Denotes.fits {b : Reg} {w q r} (h : Denotes b w q r) : b.val q r < 2^b.pins.size := by
  by_contra! large
  obtain ⟨i,hi,bit⟩ := Nat.exists_ge_and_testBit_of_ge_two_pow large
  rw [← h i,b.outside w hi] at bit
  contradiction

def marked (start n : Nat) : Array (Option Nat) := Array.ofFn fun i : Fin n => some (start+i.val)
def baseReg (cf : Linear) (p n : Nat) : Reg := ⟨cf,marked p n⟩

theorem base_read (cf : Linear) (p n : Nat) (w : Nat → Bool) (q r : Nat)
    (eqn : cf.eval q r = (decode w (consecutive p) n).toNat) : Denotes (baseReg cf p n) w q r := by
  intro i
  change parity w ((baseReg cf p n).bit i) = (cf.eval q r).testBit i
  rw [eqn,BitVec.testBit_toNat]
  by_cases hi : i < n
  · rw [decode_bit _ _ hi]
    simp [baseReg,Reg.bit,marked,hi,consecutive]
  · rw [Reg.outside _ w (by simp [baseReg,marked];omega),BitVec.getLsbD_of_ge _ _ (by omega)]

/-- One left-shifted addition. If the low addend fits entirely below the
shift, the concatenation consumes no equations or fresh pins. -/
structure Op where
  hi : Nat
  lo : Nat
  shift : Nat
  width : Nat
  deriving Inhabited

def prefixPins (b : Reg) (k : Nat) := Array.ofFn fun i : Fin k => b.pins[i.val]?.join

def combine (hi lo : Reg) (k n p : Nat) : Reg :=
  let upper := if lo.pins.size ≤ k then prefixPins hi n else marked p n
  ⟨hi.coeff.join lo.coeff k, prefixPins lo k ++ upper⟩

private theorem upper_eq (hi lo k : Nat) :
    (2^k*hi+lo)/2^k = hi + lo/2^k := by
  rw [Nat.mul_add_div (Nat.two_pow_pos k)]

private theorem lower_eq (hi lo k i : Nat) (h : i < k) :
    (2^k*hi+lo).testBit i = lo.testBit i := by
  rw [← Nat.mod_add_div lo (2^k)]
  have nonzero := Nat.two_pow_pos k
  have bound := Nat.mod_lt lo nonzero
  conv_lhs => rw [show 2^k*hi+(lo%2^k+2^k*(lo/2^k)) = 2^k*(hi+lo/2^k)+lo%2^k by ring]
  rw [Nat.testBit_two_pow_mul_add _ bound,ite_eq_left h]
  rw [Nat.mod_add_div]
  simp [h]

def upperSum (hi lo : Reg) (q r k n : Nat) := BitVec.ofNat n (hi.val q r + lo.val q r/2^k)

theorem combine_denotes {hi lo : Reg} {w q r k n p} (hh : Denotes hi w q r) (hl : Denotes lo w q r)
    (fits : (hi.coeff.join lo.coeff k).eval q r < 2^(k+n))
    (adder : k < lo.pins.size → decode w (consecutive p) n = upperSum hi lo q r k n) :
    Denotes (combine hi lo k n p) w q r := by
  intro i
  change _ = ((hi.coeff.join lo.coeff k).eval q r).testBit i
  rw [Linear.eval_join] at fits ⊢
  change 2^k*hi.val q r+lo.val q r < 2^(k+n) at fits
  change _ = (2^k*hi.val q r+lo.val q r).testBit i
  by_cases low : i < k
  · rw [lower_eq _ _ _ _ low,← hl i]
    simp [Reg.bit,combine,prefixPins,Array.getElem?_append_left,low]
  by_cases inside : i < k+n
  · have ni : i-k < n := by omega
    have e : i = (i-k)+k := by omega
    conv_rhs => rw [e,Nat.testBit_add,upper_eq]
    by_cases disjoint : lo.pins.size ≤ k
    · have small : lo.val q r < 2^k := hl.fits.trans_le (Nat.pow_le_pow_right (by decide) disjoint)
      rw [show lo.val q r / 2^k = 0 from Nat.div_eq_of_lt small,Nat.add_zero,← hh (i-k)]
      simp [Reg.bit,combine,disjoint,prefixPins,Array.getElem?_append,low,ni]
    · have eqn := congrArg (fun (v : BitVec n) => v.getLsbD (i-k)) (adder (by omega))
      simp only [decode_bit _ _ ni,upperSum,BitVec.getLsbD_ofNat,decide_eq_true ni,Bool.true_and] at eqn
      rw [← eqn]
      simp [Reg.bit,combine,disjoint,prefixPins,marked,Array.getElem?_append,low,ni,consecutive]
  · rw [Reg.outside _ _ (by simp [combine,prefixPins,marked,apply_ite Array.size];omega),
      Nat.testBit_lt_two_pow (fits.trans_le (Nat.pow_le_pow_right (by decide) (by omega)))]

end Ironwood.R1CS.Circuit.JoinSplit.Reduction
