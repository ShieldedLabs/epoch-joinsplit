import Rust.MaskRuns

/-! Each iterator step consumes exactly one element of a strided interval.
At a boundary the next interval starts at the old exclusive endpoint. -/
noncomputable section
namespace Ironwood.Verifier.Rust.MaskRuns
open Aeneas Aeneas.Std Result WP
open epoch_joinsplit.outer.layout
open Marked.Insts.CoreIterTraitsIteratorIteratorUsize
set_option maxHeartbeats 900000
set_option maxRecDepth 5000

abbrev Runs := List (ℕ × ℕ)

inductive Walk : ℕ → Runs → List ℕ → Prop
  | nil (a) : Walk a [] []
  | run {a b j n rs xs} (bits : j < 32) (fit : b ≤ 2^20)
      (stop : a + 2^j * (n+1) = b) (tail : Walk b rs xs) :
      Walk a ((b,j)::rs) (List.range' a (n+1) (2^j) ++ xs)

def walks (it : Marked) (xs : List ℕ) :=
  Walk it.next.val (it.runs.val.map describe) xs

def Step (xs : List ℕ) (r : Option Usize × Marked) :=
  match r.1 with
  | none => xs = []
  | some x => ∃ ys, xs = x.val :: ys ∧ walks r.2 ys

private theorem split {T} (s : Slice T) :
    core.slice.Slice.split_first s ⦃ r => match r with
      | none => s.val = []
      | some (x,rest) => s.val = x :: rest.val ⦄ := by
  unfold core.slice.Slice.split_first
  split <;> apply (spec_ok _).mpr <;> rename_i h <;> simpa using h

theorem advance {it xs} (h : walks it xs) : next it ⦃ Step xs ⦄ := by
  unfold walks at h
  unfold next
  apply spec_bind (split it.runs)
  rintro (_|⟨r,rs⟩) eq
  · change it.runs.val = [] at eq
    rw [eq,List.map_nil] at h
    cases h
    simp only [core.option.Option.Insts.CoreOpsTry_traitTry.branch,bind_ok,
      core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual,spec_ok]
    rfl
  · change it.runs.val = r :: rs.val at eq
    rw [eq,List.map_cons,describe] at h
    cases h with
    | @run _ _ _ n _ ys bits fit stop tail =>
      simp only [core.option.Option.Insts.CoreOpsTry_traitTry.branch,bind_ok]
      apply spec_bind (Native.powerOfTwo _ bits)
      intro stride power
      rw [Nat.mul_succ] at stop
      have space : it.next.val + stride.val ≤ Usize.max :=
        le_trans (by omega : it.next.val + stride.val ≤ 2^20) (by scalar_tac)
      step as ⟨out,ho⟩
      have pos : 0 < 2^r.log_stride.val := by positivity
      rw [power] at ho
      simp only [List.range'_succ,List.cons_append]
      split
      · rename_i last
        have endEq := congrArg UScalar.val last
        have zero : n = 0 := by
          have : 2^r.log_stride.val * n = 0 := by omega
          exact (Nat.mul_eq_zero.mp this).resolve_left pos.ne'
        subst n
        apply (spec_ok _).mpr
        refine ⟨ys,by simp,?_⟩
        rw [last]
        exact tail
      · rename_i more
        have ne : out.val ≠ r.end.val := fun e => more (UScalar.eq_of_val_eq e)
        cases n with
        | zero => simp only [Nat.mul_zero] at stop; omega
        | succ k =>
          apply (spec_ok _).mpr
          refine ⟨_,rfl,?_⟩
          change Walk out.val (it.runs.val.map describe) _
          rw [eq,List.map_cons,describe,← ho]
          exact .run bits fit (by omega) tail

theorem count {it xs} (h : walks it xs) (size : xs.length = 2248) :
    MaskSchedule.build_loop1 0#usize it ⦃ n => n.val = 2248 ⦄ := by
  unfold MaskSchedule.build_loop1
  apply loop.spec_decr_nat (fun p => 2248 - p.1.val)
    (fun p => ∃ ys, p.1.val + ys.length = 2248 ∧ walks p.2 ys)
  · rintro ⟨n,iter⟩ ⟨ys,len,w⟩
    change n.val + ys.length = 2248 at len
    unfold MaskSchedule.build_loop1.body
    apply spec_bind (advance w)
    rintro ⟨_|x,t⟩ post
    · change ys = [] at post
      subst ys
      exact (spec_ok _).mpr len
    · obtain ⟨zs,rfl,valid⟩ := post
      rw [List.length_cons] at len
      step as ⟨m,hm⟩
      exact ⟨⟨zs,by omega,valid⟩,by omega⟩
  · exact ⟨xs,(Nat.zero_add _).trans size,h⟩

end Ironwood.Verifier.Rust.MaskRuns
