import Rust.Monomials
import Rust.TerminalValues

/-! Read the normalized coordinates from the domain table. The address
above bit j selects a table entry. Bit j contributes either zero or one
in the binary subfield. -/
noncomputable section
namespace Ironwood.Verifier.Rust.Native
open Aeneas Aeneas.Std Result WP
open epoch_joinsplit epoch_joinsplit.field.gf128 epoch_joinsplit.outer.encoder.domain
open Ironwood.Inner Ironwood.Verifier.Arithmetic Monomials
set_option maxHeartbeats 1100000
set_option maxRecDepth 6000

structure Coordinates (d : Domain) (pos : Usize) (x : ℕ → GF64) : Prop where
  depth : d.tw.val.length < 32
  fits : ∀ j (hj : j < d.tw.val.length),
    pos.val >>> (j+1) < d.tw.val[j].val.length
  value : ∀ j (hj : j < d.tw.val.length),
    word (d.tw.val[j].val[pos.val >>> (j+1)]'(fits j hj)) +
      evalWord ((pos.val >>> j) % 2) = x j

theorem coordinates {d : Domain} {pos : Usize} {x : ℕ → GF64}
    (table : Coordinates d pos x) (start stop : Usize)
    (range : start.val ≤ stop.val) (limit : stop.val ≤ d.tw.val.length) :
    d.coords pos start stop ⦃ v =>
      Represents v (stop.val-start.val) (fun j => x (start.val+j)) ⦄ := by
  unfold Domain.coords Domain.coords_loop
  step
  apply loop.spec_decr_nat (fun p => stop.val - p.2.val)
    (fun p => start.val ≤ p.2.val ∧ p.2.val ≤ stop.val ∧
      Represents p.1 (p.2.val-start.val) (fun j => x (start.val+j)))
  · rintro ⟨buf,j⟩ ⟨lo,le,len,data⟩
    dsimp only at lo le len data
    simp only [Domain.coords_loop.body]
    split
    · rename_i lt
      have high : j.val < stop.val := lt
      have slot := high.trans_le limit
      have small := table.depth
      have bits : j.val+1 < UScalarTy.Usize.numBits := by
        change j.val+1 < System.Platform.numBits
        rcases System.Platform.numBits_eq with hb | hb <;> omega
      have fit := table.fits _ slot
      step
      step
      step
      step
      step
      step
      have inRange : i4.val < v.val.length := by rw [v_post,i4_post,i3_post]; exact fit
      step
      step
      step
      refine ⟨by omega,by omega,⟨by simp [out1_post,len]; omega,?_⟩,by omega⟩
      rw [out1_post]
      intro k hk
      rw [List.length_append,List.length_singleton] at hk
      by_cases old : k < buf.val.length
      · rw [List.getElem_append_left old,data k old]
      have eq : k = buf.val.length := by omega
      subst k
      simp only [List.getElem_append_right le_rfl,Nat.sub_self,List.getElem_cons_zero]
      have addr : bit.val = (pos.val >>> j.val) % 2 := by
        rw [bit_post,UScalar.cast_val_eq,i2_post,UScalar.val_and,i1_post]
        change ((pos.val >>> j.val) &&& 1) % 2^64 = _
        rw [Nat.and_one_is_mod,Nat.mod_eq_of_lt (by omega)]
      rw [show start.val + buf.val.length = j.val by omega,word,i6_post,UScalar.val_xor,
        eval_xor,addr]
      have term := table.value _ slot
      simpa only [i5_post,v_post,i4_post,i3_post,word] using term
    · have eq : j.val = stop.val := by scalar_tac
      rw [spec_ok,← eq]
      exact ⟨len,data⟩
  · simp [alloc.vec.Vec.with_capacity,range,Represents]

end Ironwood.Verifier.Rust.Native
