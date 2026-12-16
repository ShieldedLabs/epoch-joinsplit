import Proofs.Arithmetic.Binary.Schoolbook

/-! Exact unsigned arithmetic in the two scalar-split circuits. Each partial
sum is tied to the emitted carry gates and to its actual word width. -/
namespace Ironwood.R1CS.Circuit.JoinSplit.VariableBase.Integer
open BinaryWords PackedAdder

def mask (c bits : Nat) (pin : Nat) : Bus :=
  Array.ofFn fun i : Fin bits => if c.testBit i.val then #[pin] else #[]

theorem maskValue (w : Nat → Bool) (c bits pin : Nat) (bound : c<2^bits) :
    value w (mask c bits pin)=c*(w pin).toNat := by
  cases h : w pin
  · apply Nat.eq_of_testBit_eq
    intro i
    rw [bit_value]
    by_cases lo : i<bits <;> cases hc : c.testBit i <;> simp [bit,mask,lo,hc,parity,h]
  · simp only [Bool.toNat_true,Nat.mul_one]
    apply Nat.eq_of_testBit_eq
    intro i
    rw [bit_value]
    by_cases lo : i<bits
    · cases hc : c.testBit i <;> simp [bit,mask,lo,hc,parity,h]
    · have out : c.testBit i=false := Nat.testBit_lt_two_pow (bound.trans_le (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_lt lo)))
      simp [bit,mask,lo,parity,out]

structure Sum (body : ChipBody) (hi : Bus) (k : Nat) (lo : Bus) extends Result where
  meaning : ∀ w, body.LocalHolds w → w 0=true → value w bus=2^k*value w hi+value w lo

def shiftAdd (body : ChipBody) (s : Cursor) (hi : Bus) (k : Nat) (lo : Bus) : Option (Sum body hi k lo) := do
  if short : lo.size ≤ k then
    let out := window lo 0 k ++ hi
    return ⟨⟨s,out⟩,by
      intro w _ _
      have bound := (value_lt w lo).trans_le (Nat.pow_le_pow_right (by decide) short)
      simp [out,append_value,window_value,Nat.mod_eq_of_lt bound,Nat.add_comm]⟩
  else
    let width := k+max hi.size (lo.size-k)
    let ⟨r,ok⟩ ← (addShift body s hi k lo (width+1)).attach
    return ⟨r,by
      intro w sat one
      rw [(addShift_sound ok sat one).1,Nat.mod_eq_of_lt]
      have hiWidth : k+hi.size ≤ width := by dsimp [width];omega
      have loWidth : lo.size ≤ width := by dsimp [width];omega
      have hiBound : 2^k*value w hi<2^width := by
        apply lt_of_lt_of_le _ (Nat.pow_le_pow_right (by decide) hiWidth)
        rw [Nat.pow_add]
        exact Nat.mul_lt_mul_of_pos_left (value_lt w hi) (Nat.two_pow_pos _)
      have loBound := (value_lt w lo).trans_le (Nat.pow_le_pow_right (by decide) loWidth)
      rw [Nat.pow_succ];omega⟩

/-- Physical bits of the first n digits, in their little-endian integer order. -/
def digits (w : Nat → Bool) (pin : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => digits w pin n+2^n*(w (pin+n)).toNat

theorem prefixValue (w : Nat → Bool) (pin n : Nat) :
    digits w pin n=value w (pins pin n) := by
  induction n with
  | zero => exact (empty_value w).symm
  | succ n ih =>
    have split : pins pin (n+1)=pins pin n++#[#[pin+n]] := by
      simpa only [pins,Array.append_singleton,Fin.val_castSucc] using
        (Array.ofFn_succ (f := fun i : Fin (n+1) => #[pin+i.val]))
    rw [digits,ih,split,append_value,singleton_value w [pin+n]]
    simp [parity,pins]

structure Multiple (body : ChipBody) (c pin n : Nat) extends Result where
  meaning : ∀ w, body.LocalHolds w → w 0=true → value w bus=c*digits w pin n

def multiple (body : ChipBody) (s : Cursor) (c bits pin : Nat) (bound : c<2^bits) :
    (n : Nat) → Option (Multiple body c pin n)
  | 0 => some ⟨⟨s,#[]⟩,by simp [digits]⟩
  | n+1 => do
    let acc ← multiple body s c bits pin bound n
    let next ← shiftAdd body acc.after (mask c bits (pin+n)) n acc.bus
    return ⟨next.toResult,by
      intro w sat one
      rw [next.meaning w sat one,acc.meaning w sat one,maskValue w _ _ _ bound,digits]
      ring⟩

end Ironwood.R1CS.Circuit.JoinSplit.VariableBase.Integer
