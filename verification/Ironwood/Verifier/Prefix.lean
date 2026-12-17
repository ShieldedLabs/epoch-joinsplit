module
public import Ironwood.Verifier.Query

/-! Exactly the counter prefix used by one RSM2 position nonce. A caller
can decide to stop without asking for the rest of the stream. -/
@[expose] public section
noncomputable section
namespace Ironwood.Verifier.Query
open Positions

private theorem spent_le {I : Type} [DecidableEq I] (k : ℕ) (s : Finset I) (xs : List I) :
    consumed k s xs ≤ xs.length := by
  induction xs generalizing s with
  | nil => simp [consumed]
  | cons a l ih =>
    rw [consumed,List.length_cons]
    split
    · have := ih (insert a s); omega
    · omega

private theorem determined {I : Type} [DecidableEq I] (k : ℕ) (s : Finset I)
    (xs ys : List I) (n : ℕ) (len : xs.length = ys.length)
    (same : xs.take n = ys.take n) (stop : consumed k s xs ≤ n) :
    consumed k s xs = consumed k s ys ∧ collect k s xs = collect k s ys := by
  induction xs generalizing ys n s with
  | nil => cases ys <;> simp_all
  | cons a l ih =>
    cases ys with
    | nil => simp at len
    | cons b t =>
      by_cases h : s.card < k
      · simp only [consumed,collect,ite_eq_left h] at stop ⊢
        cases n with
        | zero => omega
        | succ n =>
          simp only [List.take_succ_cons,List.cons.injEq] at same
          obtain ⟨rfl,eq⟩ := same
          obtain ⟨e,f⟩ := ih (insert a s) t n (by simpa using len) eq (by omega)
          exact ⟨by rw [e],f⟩
      · simp [consumed,collect,h]

variable {b : ℕ} (h : b ≤ 64) (k : ℕ)

/-- A tag failure uses one compression. Otherwise the initial block
holds three draws and each additional block holds eight. -/
def blocks (z : Replies) : ℕ :=
  if tag z = 0 then 1 + (consumed k ∅ (List.ofFn (tape h z))+4)/8 else 1

theorem range (z : Replies) : 1 ≤ blocks h k z ∧ blocks h k z ≤ 9 := by
  have bound := spent_le k ∅ (List.ofFn (tape h z))
  rw [List.length_ofFn] at bound
  unfold blocks
  split <;> omega

def Agree (p : ℕ) (z w : Replies) := ∀ i : Fin 9, i.val < p → z i = w i

private theorem draws_agree {p : ℕ} {z w : Replies} (same : Agree p z w)
    (n : ℕ) (le : n + 5 ≤ 8*p) :
    (List.ofFn (tape h z)).take n = (List.ofFn (tape h w)).take n := by
  apply List.ext_getElem
  · simp
  intro i hi _
  simp only [List.length_take,List.length_ofFn] at hi
  simp only [List.getElem_take,List.getElem_ofFn]
  have eq : words z ⟨i,by omega⟩ = words w ⟨i,by omega⟩ := by
    by_cases early : i < 3
    · rw [immediate z ⟨i,early⟩,immediate w ⟨i,early⟩,same 0 (by change 0 < p; omega)]
    · let a : Fin 61 := ⟨i-3,by omega⟩
      have back : (⟨i,by omega⟩ : Fin 64) = ⟨3+a.val,by omega⟩ := by ext; dsimp [a]; omega
      rw [back,continued,continued,same _ (by dsimp [a];omega)]
  simp only [tape,eq]

theorem locality {p : ℕ} {z w : Replies} (same : Agree p z w) (stop : blocks h k z ≤ p) :
    blocks h k z = blocks h k w ∧ draw h k z = draw h k w := by
  have pos := (range h k z).1.trans stop
  have zero := same 0 (show 0 < p by omega)
  have test : tag z = 0 ↔ tag w = 0 := by rw [work,work,zero]
  unfold blocks draw at *
  by_cases good : tag z = 0
  · simp only [ite_eq_left good,ite_eq_left (test.mp good)] at stop ⊢
    let n := consumed k ∅ (List.ofFn (tape h z))
    have eq := draws_agree h same n (by unfold n; omega)
    obtain ⟨e,f⟩ := determined k ∅ _ _ n (by simp) eq le_rfl
    simp only [outcome,select,zero,e,f,true_and]
    rfl
  · simp [good,mt test.mpr good]

end Ironwood.Verifier.Query
