import Proofs.Arithmetic.Binary.Reduction
import Proofs.Arithmetic.Residues.Leaf.Compress

/-! Little-endian affine-word operations for the direct binary multiplier.
Windows zero-extend. Concatenation and every checked word addition have
their usual precise integer semantics. -/
namespace Ironwood.R1CS.Circuit.JoinSplit.BinaryWords
open PackedAdder

def bit (x : Bus) (i : Nat) : List Nat := (x[i]?.getD #[]).toList
def value (w : Nat → Bool) (x : Bus) := (decode w (bit x) x.size).toNat
def window (x : Bus) (off n : Nat) : Bus := Array.ofFn fun i : Fin n => x[off+i.val]?.getD #[]
@[simp] theorem window_size (x : Bus) (off n : Nat) : (window x off n).size=n := by simp [window]

def pins (p n : Nat) : Bus := Array.ofFn fun i : Fin n => #[p+i.val]

theorem value_lt (w : Nat → Bool) (x : Bus) : value w x < 2^x.size := (decode w (bit x) _).isLt

theorem bit_value (w : Nat → Bool) (x : Bus) (i : Nat) : (value w x).testBit i = parity w (bit x i) := by
  simp only [value,BitVec.testBit_toNat]
  by_cases hi : i<x.size
  · exact decode_bit _ _ hi
  · simp [BitVec.getLsbD_of_ge _ _ (by omega : x.size ≤ i),bit,Array.getElem?_eq_none (by omega : x.size≤i),parity]

theorem window_value (w : Nat → Bool) (x : Bus) (off n : Nat) :
    value w (window x off n) = (value w x / 2^off)%2^n := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [bit_value,Nat.testBit_mod_two_pow,Nat.testBit_div_two_pow,bit_value]
  by_cases h : i<n
  · simp [bit,window,h,Nat.add_comm i off]
  · simp [bit,window,h,parity]

theorem append_value (w : Nat → Bool) (x y : Bus) :
    value w (x++y) = value w x+2^x.size*value w y := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.add_comm,Nat.testBit_two_pow_mul_add _ (value_lt w x),bit_value]
  by_cases h : i<x.size <;> simp [h,bit_value,bit,Array.getElem?_append]

theorem pins_bit (p n i : Nat) (hi : i<n) : bit (pins p n) i = [p+i] := by simp [bit,pins,hi]

theorem pins_value (w : Nat → Bool) (p n : Nat) : value w (pins p n) = (decode w (consecutive p) n).toNat := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [bit_value,BitVec.testBit_toNat]
  by_cases hi : i<n
  · rw [decode_bit _ _ hi,pins_bit p n i hi];rfl
  · simp [pins,bit,hi,parity,BitVec.getLsbD_of_ge _ _ (by omega : n≤i)]

structure Cursor where
  gate : Nat
  pin : Nat
  deriving Inhabited, Repr

structure Result where
  after : Cursor
  bus : Bus
  deriving Inhabited

def add (body : ChipBody) (s : Cursor) (n : Nat) (x y : Bus) : Option Result := do
  guard (0<n && x.size==n && y.size==n && checkAdder (n-1) body s.gate (bit x) (bit y) (consecutive s.pin))
  return ⟨⟨s.gate+n,s.pin+n⟩,pins s.pin n⟩

theorem add_sound {body : ChipBody} {s : Cursor} {n : Nat} {x y : Bus} {r : Result} (ok : add body s n x y=some r)
    {w : Nat → Bool} (sat : body.LocalHolds w) (one : w 0=true) :
    value w r.bus=(value w x+value w y)%2^n ∧ r.bus.size=n := by
  unfold add at ok
  by_cases h : 0<n && x.size==n && y.size==n && checkAdder (n-1) body s.gate (bit x) (bit y) (consecutive s.pin)
  · simp [h] at ok
    subst r
    simp only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at h
    obtain ⟨⟨⟨pos,xs⟩,ys⟩,gate⟩ := h
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
    have sum := (addEquations_iff (Nat.zero_lt_succ _) ..).mp (checkAdder_sound gate sat one)
    refine ⟨?_,by simp [pins]⟩
    rw [pins_value,show value w x=(decode w (bit x) (k+1)).toNat by unfold value;rw [xs],
      show value w y=(decode w (bit y) (k+1)).toNat by unfold value;rw [ys]]
    exact congrArg BitVec.toNat sum
  · simp [h] at ok

/-- Add a high word shifted by k, reusing the unmodified low k forms. -/
def addShift (body : ChipBody) (s : Cursor) (hi : Bus) (k : Nat) (lo : Bus) (width : Nat) : Option Result := do
  let upper := width-k
  guard (k<width)
  let low := window lo 0 k
  if lo.size ≤ k then return ⟨s,low++window hi 0 upper⟩
  let sum ← add body s upper (window hi 0 upper) (window lo k upper)
  return ⟨sum.after,low++sum.bus⟩

private theorem splitAdd (a b k n : Nat) :
    (2^k*a+b)%2^(k+n) = b%2^k+2^k*((a+b/2^k)%2^n) := by
  rw [Nat.pow_add,Nat.mod_mul,Nat.mul_add_mod,Nat.mul_add_div (Nat.two_pow_pos _)]

theorem addShift_sound {body : ChipBody} {s : Cursor} {hi lo : Bus} {k width : Nat} {r : Result}
    (ok : addShift body s hi k lo width = some r) {w : Nat → Bool} (sat : body.LocalHolds w) (one : w 0=true) :
    value w r.bus = (2^k*value w hi+value w lo)%2^width ∧ r.bus.size=width := by
  by_cases active : k<width
  · have whole : width=k+(width-k) := by omega
    have eqn := splitAdd (value w hi) (value w lo) k (width-k)
    rw [←whole] at eqn
    by_cases short : lo.size≤k
    · simp [addShift,active,short] at ok
      subst r
      have below := (value_lt w lo).trans_le (Nat.pow_le_pow_right (by decide) short)
      simp only [append_value,window_value,window_size,Nat.pow_zero,Nat.div_one,Array.size_append,
        ←whole,eqn,Nat.div_eq_of_lt below,Nat.add_zero,and_self]
    · cases h : add body s (width-k) (window hi 0 (width-k)) (window lo k (width-k)) with
      | none => simp [addShift,active,short,h] at ok
      | some t =>
        simp [addShift,active,short,h] at ok
        subst r
        have result := add_sound h sat one
        simp only [append_value,window_value,window_size,Nat.pow_zero,Nat.div_one,Array.size_append,
          result.2,←whole,eqn,result.1]
        simp only [Nat.mod_add_mod,Nat.add_mod_mod,and_self]
  · simp [addShift,active] at ok

end Ironwood.R1CS.Circuit.JoinSplit.BinaryWords
