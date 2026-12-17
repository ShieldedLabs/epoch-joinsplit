import Rust.Scalar

/-! A table of binary subset sums. Only the prefix just built is read,
so the initial contents of the scratch array are immaterial. -/
noncomputable section
namespace Ironwood.Verifier.Rust.Native.ByteTable
open Aeneas Aeneas.Std Result WP
open epoch_joinsplit.field.gf128 epoch_joinsplit.field.linear
open Finset
set_option maxHeartbeats 750000
set_option maxRecDepth 5000

abbrev Chunk := Std.Array F128 256#usize
abbrev Table (n : Usize) := Std.Array Chunk n

def selected (f : ℕ → F128) (d m : ℕ) : F128 :=
  ∑ j ∈ range d, if m.testBit j then f j else 0

private theorem low {d m : ℕ} (f : ℕ → F128) (lt : m < 2^d) :
    selected f (d+1) m = selected f d m := by
  simp [selected,sum_range_succ,Nat.testBit_lt_two_pow lt]

private theorem high {d m : ℕ} (f : ℕ → F128) (lt : m < 2^d) :
    selected f (d+1) (2^d + m) = selected f d m + f d := by
  simp only [selected,sum_range_succ,Nat.testBit_two_pow_add_eq,Nat.testBit_lt_two_pow lt,
    Bool.not_false,ite_true]
  congr 1
  exact sum_congr rfl fun j hj => by rw [Nat.testBit_two_pow_add_gt (mem_range.mp hj)]

def Prefix (f : ℕ → F128) (d n : ℕ) (out : Chunk) :=
  ∀ j (hj : j < out.val.length), j < n → out.val[j] = selected f d j

private theorem double (f : ℕ → F128) (d : ℕ) (hd : d < 8) (bit : Usize)
    (size : bit.val = 2^d) (out : Chunk) (init : Prefix f d bit.val out) :
    fill_byte_loop0_loop0 out bit (f d) 0#usize
      ⦃ a => Prefix f (d+1) (2^(d+1)) a ⦄ := by
  have fit : bit.val ≤ 128 := size ▸ Nat.pow_le_pow_right (by decide : 0 < 2) (show d ≤ 7 by omega)
  unfold fill_byte_loop0_loop0
  apply loop.spec_decr_nat (fun s => bit.val - s.2.val)
    (fun s => s.2.val ≤ bit.val ∧ Prefix f (d+1) (bit.val + s.2.val) s.1)
  · rintro ⟨a,m⟩ ⟨le,data⟩
    dsimp only at le data
    simp only [fill_byte_loop0_loop0.body]
    split
    · rename_i lt
      step as ⟨x,hx⟩
      rw [xor_eq,bind_ok]
      step as ⟨i,hi⟩
      step as ⟨v,hv⟩
      step as ⟨k,hk⟩
      rw [hk]
      refine ⟨by scalar_tac,?_,by scalar_tac⟩
      rw [hv]
      intro j hj bound
      simp only [Array.set_val_eq]
      by_cases last : i.val = j
      · subst j
        rw [List.getElem_set_self,hx,data _ _ (by scalar_tac),hi,low f (by scalar_tac),size,high f (by scalar_tac)]
      · rw [List.getElem_set_ne last,data _ _ (by omega)]
    · simp only [spec_ok]
      rw [show m.val = bit.val by scalar_tac] at data
      rw [pow_succ,← size,Nat.mul_two]
      exact data
  · refine ⟨by scalar_tac,?_⟩
    intro j hj lt
    rw [low f (by scalar_tac)]
    exact init j hj (by scalar_tac)

variable {B N : Usize} (basis : Std.Array F128 B)

def group (start j : ℕ) := lookup basis.val (start+j)

private theorem byte (start : Usize) (fits : start.val + 8 ≤ B.val) (out : Chunk) :
    fill_byte basis start out ⦃ a => Prefix (group basis start.val) 8 256 a ⦄ := by
  unfold fill_byte
  simp only [F128.ZERO,bind_ok]
  step as ⟨a,ha⟩
  unfold fill_byte_loop0
  apply loop.spec_decr_nat (fun s => 8 - s.2.val)
    (fun s => s.2.val ≤ 8 ∧ Prefix (group basis start.val) s.2.val (2^s.2.val) s.1)
  · rintro ⟨v,i⟩ ⟨le,data⟩
    dsimp only at le data
    simp only [fill_byte_loop0.body]
    split
    · rename_i lt
      apply spec_bind (powerOfTwo i (by omega))
      intro bit size
      step as ⟨j,hj⟩
      step as ⟨bi,hbi⟩
      have val : bi = group basis start.val i.val := by
        simp [group,lookup,← hj,List.getElem?_eq_getElem (show j.val < basis.val.length by scalar_tac),hbi]
      rw [val]
      apply spec_bind (double _ i.val (by scalar_tac) bit size v (size ▸ data))
      intro w hw
      step as ⟨k,hk⟩
      rw [hk]
      exact ⟨by scalar_tac,hw,by scalar_tac⟩
    · have last : i.val = 8 := by scalar_tac
      rw [last] at data
      simp only [spec_ok]
      exact data
  · refine ⟨by scalar_tac,?_⟩
    rw [ha]
    intro j hj lt
    have : j = 0 := by simpa using lt
    subst j
    simp [Array.set_val_eq,selected]

def Built (tbl : Table N) (n : ℕ) :=
  ∀ g (hg : g < tbl.val.length), g < n → Prefix (group basis (8*g)) 8 256 tbl.val[g]

theorem filled (tbl : Table N) (width : 8 * N.val = B.val) :
    fill basis tbl ⦃ t => Built basis t N.val ⦄ := by
  unfold fill fill_loop
  apply loop.spec_decr_nat (fun s => N.val - s.2.val)
    (fun s => s.2.val ≤ N.val ∧ Built basis s.1 s.2.val)
  · rintro ⟨a,g⟩ ⟨le,data⟩
    dsimp only at le data
    simp only [fill_loop.body]
    split
    · rename_i lt
      step as ⟨i,hi⟩
      step
      apply spec_bind (byte basis i (by scalar_tac) _)
      intro w hw
      step as ⟨k,hk⟩
      rw [hk]
      refine ⟨by scalar_tac,?_,by scalar_tac⟩
      intro j hj bound
      simp only [index_mut_back_post,Array.set_val_eq]
      by_cases last : g.val = j
      · subst j
        rw [List.getElem_set_self]
        rw [hi] at hw
        exact hw
      · rw [List.getElem_set_ne last]
        exact data j _ (by omega)
    · rw [show g.val = N.val by scalar_tac] at data
      simp only [spec_ok]
      exact data
  · exact ⟨by scalar_tac,fun _ _ lt => by scalar_tac⟩

end Ironwood.Verifier.Rust.Native.ByteTable
