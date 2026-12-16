import Proofs.Arithmetic.Reduction.Word

/-! Replay the quotient-times-modulus addition chain from the packed matrices.
The predicted widths bound each integer operation even for the largest
dishonest 258-bit quotient and 255-bit remainder. -/
namespace Ironwood.R1CS.Circuit.JoinSplit.Reduction
open PackedAdder

structure Cursor where
  regs : Array Reg
  pin : Nat
  gate : Nat

def Cursor.high (s : Cursor) (o : Op) := s.regs[o.hi]!
def Cursor.low (s : Cursor) (o : Op) := s.regs[o.lo]!
def Cursor.result (s : Cursor) (o : Op) :=
  combine (s.high o) (s.low o) o.shift (o.width-o.shift) s.pin
def Cursor.cost (s : Cursor) (o : Op) :=
  if (s.low o).pins.size ≤ o.shift then 0 else o.width-o.shift
def Cursor.next (s : Cursor) (o : Op) : Cursor :=
  ⟨s.regs.push (s.result o),s.pin+s.cost o,s.gate+s.cost o⟩

def Cursor.check (s : Cursor) (body : ChipBody) (o : Op) (qBits := 258) : Bool :=
  let h := s.high o
  let l := s.low o
  let n := o.width-o.shift
  decide (o.hi < s.regs.size ∧ o.lo < s.regs.size ∧ o.shift < o.width ∧
    (s.result o).coeff.eval (2^qBits-1) (2^255-1) < 2^o.width) &&
    (if l.pins.size ≤ o.shift then true else
      checkAdder (n-1) body s.gate (h.crop 0) (l.crop o.shift) (consecutive s.pin))

def Valid (s : Cursor) (w : Nat → Bool) (q r : Nat) := ∀ b ∈ s.regs, Denotes b w q r

theorem Linear.eval_le_max (a : Linear) {q r qBits : Nat} (hq : q < 2^qBits) (hr : r < 2^255) :
    a.eval q r ≤ a.eval (2^qBits-1) (2^255-1) :=
  Nat.add_le_add (Nat.mul_le_mul_left _ (by omega)) (Nat.mul_le_mul_left _ (by omega))

theorem valid_next {s : Cursor} {body : ChipBody} {o : Op} {w q r qBits}
    (ok : s.check body o qBits) (sat : body.LocalHolds w) (unit : w 0 = true)
    (v : Valid s w q r) (hq : q < 2^qBits) (hr : r < 2^255) : Valid (s.next o) w q r := by
  obtain ⟨params,add⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨hi,lo,shift,bound⟩ := of_decide_eq_true params
  have a := v (s.high o) (by simp [Cursor.high,getElem!_pos s.regs o.hi hi])
  have b := v (s.low o) (by simp [Cursor.low,getElem!_pos s.regs o.lo lo])
  intro x hx
  rcases Array.mem_push.mp hx with old | rfl
  · exact v x old
  · apply combine_denotes a b
    · rw [show o.shift+(o.width-o.shift) = o.width by omega]
      exact (Linear.eval_le_max _ hq hr).trans_lt bound
    · intro overlap
      simp only [show ¬(s.low o).pins.size ≤ o.shift by omega,↓reduceIte] at add
      generalize hn : o.width-o.shift = m at add ⊢
      obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show m ≠ 0 by omega)
      simp only [Nat.succ_sub_one] at add
      have bits : decode w (consecutive s.pin) (j+1) = _ := (addEquations_iff (Nat.zero_lt_succ _) ..).mp (checkAdder_sound add sat unit)
      simpa only [a.read,b.read,Nat.pow_zero,Nat.div_one,upperSum,BitVec.ofNat_add] using bits

def checkOps (body : ChipBody) (ops : List Op) (s : Cursor) (qBits := 258) : Bool := match ops with
  | [] => true
  | o::os => s.check body o qBits && checkOps body os (s.next o) qBits

def finish (ops : List Op) (s : Cursor) := ops.foldl Cursor.next s

theorem valid_finish {body : ChipBody} {w q r qBits} (sat : body.LocalHolds w) (unit : w 0 = true)
    (hq : q < 2^qBits) (hr : r < 2^255) (ops : List Op) (s : Cursor) (v : Valid s w q r)
    (ok : checkOps body ops s qBits) : Valid (finish ops s) w q r := by
  induction ops generalizing s with
  | nil => exact v
  | cons o os ih =>
    obtain ⟨head,tail⟩ := Bool.and_eq_true_iff.mp ok
    exact ih _ (valid_next head sat unit v hq hr) tail

/-- Initial ABI is the 512-bit input, quotient hint and remainder hint.
The first three gates check that the high remainder bits vanish. -/
def start : Cursor := ⟨#[baseReg ⟨1,0⟩ 513 258,baseReg ⟨0,1⟩ 771 255,⟨⟨0,0⟩,#[]⟩],1029,3⟩
def quotient (w : Nat → Bool) := (decode w (consecutive 513) 258).toNat
def remainder (w : Nat → Bool) := (decode w (consecutive 771) 255).toNat
def dividend (w : Nat → Bool) := (decode w (consecutive 1) 512).toNat

theorem start_valid (w : Nat → Bool) : Valid start w (quotient w) (remainder w) := by
  intro b hb
  simp only [start,List.mem_toArray,List.mem_cons,List.not_mem_nil,or_false] at hb
  rcases hb with rfl|rfl|rfl
  · apply base_read; simp [Linear.eval,quotient]
  · apply base_read; simp [Linear.eval,remainder]
  · intro i; simp [Reg.val,Linear.eval,Reg.bit,parity]

end Ironwood.R1CS.Circuit.JoinSplit.Reduction
