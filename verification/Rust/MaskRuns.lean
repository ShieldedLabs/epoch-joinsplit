import Rust.Scalar
import Ironwood.Privacy.Algebra.Order

/-! Mask runs in the production key. The endpoint of each prefix is
twice its pair count, scaled by the stride at that fold. -/
noncomputable section
namespace Ironwood.Verifier.Rust.MaskRuns
open Aeneas Aeneas.Std Result WP
open epoch_joinsplit epoch_joinsplit.outer.layout
open Ironwood.Privacy.Mask
set_option maxHeartbeats 950000
set_option maxRecDepth 5000

def boundary : ℕ → ℕ
  | 0 => 0
  | i+1 => count (12-i) * 2^(i+1)

def total (n : ℕ) := 128 + (counts.take n).sum

-- Consecutive folds can have the same endpoint. Rust stores only nonempty runs.
def segments : ℕ → List (ℕ × ℕ)
  | 0 => []
  | i+1 => if boundary i < boundary (i+1)
      then segments i ++ [(boundary (i+1),i)] else segments i

theorem length_le (i : ℕ) : (segments i).length ≤ i := by
  induction i with
  | zero => exact le_rfl
  | succ i ih =>
    rw [segments]
    split
    · simpa only [List.length_append,List.length_singleton,Nat.add_le_add_iff_right] using ih
    · omega

def describe (r : MarkRun) := (r.end.val,r.log_stride.val)

def Built (i : ℕ) (v : alloc.vec.Vec MarkRun) (start masks : Usize) : Prop :=
  i ≤ 13 ∧ v.val.map describe = segments i ∧ start.val = boundary i ∧ masks.val = total i

private theorem limits (i : Fin 13) :
    let c := (MaskSchedule.COUNTS.val[i.val]'(by rw [Array.property]; exact i.isLt)).val
    boundary i.val ≤ boundary (i.val+1) ∧ boundary (i.val+1) ≤ 2^20 ∧
    c * 2^(i.val+1) = boundary (i.val+1) ∧ total i.val + c = total (i.val+1) ∧
    total (i.val+1) ≤ 2696 := by
  unfold MaskSchedule.COUNTS
  revert i
  decide +kernel

theorem construct (folds space : Usize) (size : folds.val = 13) :
    MaskSchedule.build_loop0 MaskSchedule.COUNTS folds
      (alloc.vec.Vec.with_capacity MarkRun space) 0#usize outer.TERMINAL 0#usize
    ⦃ p => Built 13 p.1 p.2.1 p.2.2 ⦄ := by
  unfold MaskSchedule.build_loop0
  apply loop.spec_decr_nat (fun p => 13 - p.2.2.2.val)
    (fun p => Built p.2.2.2.val p.1 p.2.1 p.2.2.1)
  · rintro ⟨v,start,masks,i⟩ ⟨le,data,hs,hm⟩
    dsimp only at le data hs hm
    simp only [MaskSchedule.build_loop0.body]
    split
    · rename_i lt
      have small : i.val < 13 := by scalar_tac
      obtain ⟨ordered,bound,mul,add,max⟩ := limits ⟨i.val,small⟩
      dsimp only at ordered bound mul add max
      have len := congrArg List.length data
      rw [List.length_map] at len
      have boundLen := len.trans_le (length_le i.val)
      step as ⟨c,hc⟩
      step as ⟨j,hj⟩
      have bits : j.val < System.Platform.numBits := by
        rcases System.Platform.numBits_eq with hb | hb <;> omega
      step as ⟨stop,hstop⟩
      have fits : boundary (i.val+1) < Usize.size :=
        lt_of_le_of_lt bound (by scalar_tac)
      rw [Nat.shiftLeft_eq,hc,hj,mul,Nat.mod_eq_of_lt fits] at hstop
      have grows : start ≤ stop := by scalar_tac
      simp only [massert,ite_eq_left grows,bind_ok]
      split
      · rename_i grow
        have positive : boundary i.val < boundary (i.val+1) := by scalar_tac
        step
        step
        rw [hj]
        refine ⟨⟨small,?_,hstop,?_⟩,by omega⟩
        · rw [start1,List.map_append,data,segments,ite_eq_left positive]
          simp only [List.map_singleton,describe,hstop]
        · rw [← hc] at add; omega
      · rename_i same
        have endEq : boundary i.val = boundary (i.val+1) := by scalar_tac
        simp only [bind_ok]
        step
        rw [hj]
        refine ⟨⟨small,?_,hs.trans endEq,?_⟩,by omega⟩
        · rw [segments,ite_eq_right endEq.not_lt,data]
        · rw [← hc] at add; omega
    · have eq : i.val = 13 := by scalar_tac
      rw [eq] at data hs hm
      exact (spec_ok _).mpr ⟨le_rfl,data,hs,hm⟩
  · unfold outer.TERMINAL
    exact ⟨show 0 ≤ 13 by decide,rfl,rfl,rfl⟩

end Ironwood.Verifier.Rust.MaskRuns
