import Review.Challenges.AllDraws

/-! Separate the compression history from the structured history. Within
each typed context the exact sequence of entries is preserved, even
when the observer used that context before the proof started. -/
noncomputable section
namespace Review.Fields
open Drift Ironwood Boundary Outer Binary Folding OuterProof
open Privacy.RS Privacy.RS.Concrete Finset
open FiatShamir.Blake3 (Digest)
open scoped Classical BigOperators
set_option synthInstance.maxSize 5000
set_option maxRecDepth 6500
set_option maxHeartbeats 1500000
open Outer.Family Commitment

structure SplitLog (h l : Online.Log) (r : History) : Prop where
  raw : Online.raw h = r
  other : ∀ c, c ≠ .raw → slice h c = slice l c

namespace SplitLog

variable {h l : Online.Log} {r : History}

theorem start (h : Online.Log) : SplitLog h h (Online.raw h) := ⟨rfl,fun _ _ => rfl⟩

theorem structured (ok : SplitLog h l r) (c : Online.Context) (ne : c ≠ .raw)
    (log : Log (Online.Reply c)) :
    SplitLog (h ++ liftLog c log) (l ++ liftLog c log) r := by
  induction log using List.reverseRecOn with
  | nil => simpa only [liftLog,List.map_nil,List.append_nil] using ok
  | append_singleton t e ih =>
    rcases e with ⟨i,a⟩
    simp only [liftLog,List.map_append,List.map_singleton,← List.append_assoc]
    refine ⟨(Family.other (O := Online.Reply) (i := i) _ a ne).trans ih.raw,?_⟩
    intro b diff
    have kept := ih.other b diff
    simp only [slice,List.filterMap_append,liftLog] at kept ⊢
    exact congrArg (· ++ _) kept

theorem query (ok : SplitLog h l r) (k : Online.Input .raw) (a : Online.Reply .raw k) :
    SplitLog (h ++ [⟨⟨.raw,k⟩,a⟩]) l (r ++ [⟨k,a⟩]) := by
  refine ⟨(Family.same h a).trans (congrArg (· ++ _) ok.raw),?_⟩
  intro b diff
  exact (Family.other h a (Ne.symm diff)).trans (ok.other b diff)

variable {A : Type}

theorem run (p : Algo (Online.Reply .raw) A) (ok : SplitLog h l r)
    (f : Online.Log → A → ℝ) (g : History → A → ℝ)
    (eq : ∀ a h' r', SplitLog h' l r' → f h' a = g r' a) :
    (scope .raw p).expect h f = p.expect r g := by
  induction p generalizing h r with
  | done a => exact eq a h r ok
  | query k next ih =>
    have hit : h.lookup ⟨.raw,k⟩ = r.lookup k := by
      rw [← ok.raw]
      exact (Family.lookup h .raw k).symm
    rw [scope,Algo.expect,Algo.expect,hit]
    cases r.lookup k with
    | some a => exact ih a ok
    | none => exact expect_congr rfl fun a _ => ih a (ok.query k a)

end SplitLog

end Review.Fields
