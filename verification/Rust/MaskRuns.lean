import Rust.Key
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
def segments (n : ℕ) := (List.range n).map fun i => (boundary (i+1),i)
def describe (r : MarkRun) := (r.end.val,r.log_stride.val)

def Built (i : ℕ) (v : alloc.vec.Vec MarkRun) (start masks : Usize) : Prop :=
  i ≤ 13 ∧ v.val.map describe = segments i ∧ start.val = boundary i ∧ masks.val = total i

private theorem limits (i : Fin 13) :
    let c := (MaskSchedule.COUNTS.val[i.val]'(by rw [Array.property]; exact i.isLt)).val
    boundary i.val < boundary (i.val+1) ∧ boundary (i.val+1) ≤ 2^20 ∧
    c * 2^(i.val+1) = boundary (i.val+1) ∧ total i.val + c = total (i.val+1) ∧
    total (i.val+1) ≤ 2248 := by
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
      obtain ⟨strict,bound,mul,add,max⟩ := limits ⟨i.val,small⟩
      dsimp only at strict bound mul add max
      have len := congrArg List.length data
      simp only [List.length_map,segments,List.length_range] at len
      step as ⟨c,hc⟩
      step as ⟨j,hj⟩
      have bits : j.val < System.Platform.numBits := by
        rcases System.Platform.numBits_eq with hb | hb <;> omega
      step as ⟨stop,hstop⟩
      have fits : boundary (i.val+1) < Usize.size :=
        lt_of_le_of_lt bound (by scalar_tac)
      rw [Nat.shiftLeft_eq,hc,hj,mul,Nat.mod_eq_of_lt fits] at hstop
      have grow : start < stop := by scalar_tac
      simp only [massert,ite_eq_left (le_of_lt grow),ite_eq_left grow,bind_ok]
      step
      step
      rw [hj]
      refine ⟨⟨small,?_,hstop,?_⟩,by omega⟩
      · rw [start1,List.map_append,data]
        simp only [segments,List.range_succ,List.map_append,List.map_singleton,describe,hstop]
      · rw [total_masks1_post,hm,hc,add]
    · have eq : i.val = 13 := by scalar_tac
      rw [eq] at data hs hm
      exact (spec_ok _).mpr ⟨le_rfl,data,hs,hm⟩
  · unfold outer.TERMINAL
    exact ⟨show 0 ≤ 13 by decide,rfl,rfl,rfl⟩

end Ironwood.Verifier.Rust.MaskRuns
