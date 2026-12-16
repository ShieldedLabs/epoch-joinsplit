import Proofs.Arithmetic.Reduction.Correctness

namespace Ironwood.R1CS.Circuit.JoinSplit.Reduction
open PackedAdder

def Agree (n : Nat) (u v : Nat → Bool) := ∀ i < n, u i = v i
def PrefixHolds (d : ChipBody) (w : Nat → Bool) (endGate : Nat) := ∀ i < endGate, HoldsAt d w i

theorem agree_trans {n u v z} (a : Agree n u v) (b : Agree n v z) : Agree n u z :=
  fun i h => (a i h).trans (b i h)

theorem agree_lower {n m u z} (a : Agree n u z) (le : m ≤ n) : Agree m u z :=
  fun i h => a i (by omega)

def install (w : Nat → Bool) (p x : Nat) := fun i => if i < p then w i else x.testBit (i-p)

theorem install_keep (w : Nat → Bool) (p x : Nat) : Agree p w (install w p x) :=
  fun i hi => by simp [install,hi]

theorem installed {z w : Nat → Bool} {p n x : Nat} (a : Agree (p+n) (install w p x) z) :
    decode z (consecutive p) n = BitVec.ofNat n x := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [decode_bit _ _ hi,BitVec.getLsbD_ofNat,decide_eq_true hi,Bool.true_and]
  simp only [consecutive,parity,Bool.xor_false,← a (p+i) (by omega),install,
    show ¬p+i < p by omega,↓reduceIte,Nat.add_sub_cancel_left]

/-- Each allocated sum word can be installed without invalidating any
earlier register interpretation or physical gate. -/
theorem extend_next {s : Cursor} {body : ChipBody} {o : Op} {w q r qBits}
    (ok : s.check body o qBits) (unit : w 0 = true) (pos : 0 < s.pin) (hq : q < 2^qBits) (hr : r < 2^255)
    (old : ∀ z, Agree s.pin w z → Valid s z q r ∧ PrefixHolds body z s.gate) :
    ∃ v, Agree s.pin w v ∧ ∀ z, Agree (s.next o).pin v z →
      Valid (s.next o) z q r ∧ PrefixHolds body z (s.next o).gate := by
  obtain ⟨params,add⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨hi,lo,shift,bound⟩ := of_decide_eq_true params
  let value := (s.high o).val q r + (s.low o).val q r / 2^o.shift
  let v := install w s.pin value
  have keep : Agree s.pin w v := install_keep w s.pin value
  refine ⟨v,keep,fun z az => ?_⟩
  have keepZ := agree_trans keep (agree_lower az (Nat.le_add_right ..))
  obtain ⟨valid,previous⟩ := old z keepZ
  have h := valid (s.high o) (by simp [Cursor.high,getElem!_pos s.regs o.hi hi])
  have l := valid (s.low o) (by simp [Cursor.low,getElem!_pos s.regs o.lo lo])
  have upper (overlap : o.shift < (s.low o).pins.size) :
      decode z (consecutive s.pin) (o.width-o.shift) = upperSum (s.high o) (s.low o) q r o.shift (o.width-o.shift) := by
    apply installed (w := w)
    simpa [Cursor.next,Cursor.cost,show ¬(s.low o).pins.size ≤ o.shift by omega,v] using az
  constructor
  · intro reg member
    rcases Array.mem_push.mp member with before | rfl
    · exact valid reg before
    · apply combine_denotes h l _ upper
      rw [show o.shift+(o.width-o.shift) = o.width by omega]
      exact (Linear.eval_le_max _ hq hr).trans_lt bound
  · intro i hi'
    by_cases oldGate : i < s.gate
    · exact previous _ oldGate
    have overlap : o.shift < (s.low o).pins.size := by
      by_contra! disjoint
      simp [Cursor.next,Cursor.cost,disjoint] at hi'
      omega
    have one := (keepZ 0 pos).symm.trans unit
    have sum := upper overlap
    have length : i-s.gate < o.width-o.shift := by
      simp only [Cursor.next,Cursor.cost,show ¬(s.low o).pins.size ≤ o.shift by omega,↓reduceIte] at hi'
      omega
    simp only [show ¬(s.low o).pins.size ≤ o.shift by omega,↓reduceIte] at add
    generalize hn : o.width-o.shift = m at add sum length
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show m ≠ 0 by omega)
    simp only [Nat.succ_sub_one] at add
    rw [show i = s.gate+(i-s.gate) by omega]
    apply checkAdder_complete add one _ _ length
    simpa only [h.read,l.read,Nat.pow_zero,Nat.div_one,upperSum,BitVec.ofNat_add] using sum

theorem extend_ops {body : ChipBody} {q r qBits} (hq : q < 2^qBits) (hr : r < 2^255)
    (ops : List Op) (s : Cursor) (w : Nat → Bool) (unit : w 0 = true) (pos : 0 < s.pin)
    (ok : checkOps body ops s qBits)
    (old : ∀ z, Agree s.pin w z → Valid s z q r ∧ PrefixHolds body z s.gate) :
    ∃ v, Agree s.pin w v ∧ ∀ z, Agree (finish ops s).pin v z →
      Valid (finish ops s) z q r ∧ PrefixHolds body z (finish ops s).gate := by
  induction ops generalizing s w with
  | nil => exact ⟨w,fun _ _ => rfl,old⟩
  | cons o os ih =>
    obtain ⟨head,tail⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨v,keep,ext⟩ := extend_next head unit pos hq hr old
    have pin : s.pin ≤ (s.next o).pin := Nat.le_add_right ..
    obtain ⟨z,next,rest⟩ := ih _ v ((keep 0 pos).symm.trans unit) (by omega) tail ext
    exact ⟨z,agree_trans keep (agree_lower next pin),rest⟩

end Ironwood.R1CS.Circuit.JoinSplit.Reduction
