import Privacy.Forest
import Ironwood.Inner.Tower

/-! Count the fresh queries before the commitment and after it. The
simulator's own queries do not spend the observer's allowance. -/
noncomputable section
namespace Ironwood.Privacy.Trees
open Drift.Probability Drift.Data IdealLeaf IdealLeaf.Merkle Ironwood.Inner
open scoped Classical

def Limited (q : ℕ) (D : Observer GF128) :=
  ∀ view pub, EveryLeaf (D view) pub fun post _ =>
    ∃ suffix, post = pub ++ suffix ∧ suffix.length ≤ q

namespace Forest

theorem work (l : Log (Oracle GF128)) {q : ℕ} (h : l.length ≤ q) :
    totalWork (rate (F := GF128)) l ≤ q / (2:ℝ)^384 := by
  refine le_trans (b := (l.length:ℝ) / 2^384) ?_ (by gcongr)
  clear h
  induction l with
  | nil => simp [totalWork]
  | cons a l ih =>
    change (rate (F := GF128)) a.idx + totalWork (rate (F := GF128)) l ≤ _
    rw [List.length_cons,Nat.cast_add,Nat.cast_one,add_div,add_comm]
    exact add_le_add ih (by simp only [rate,card_gf128,Nat.cast_pow,Nat.cast_ofNat,← pow_mul,one_div]; exact le_rfl)

theorem price {Ω : Type} (t : Forest GF128 Ω) (l : Log (Oracle GF128))
    (D : Observer GF128) {a b : ℕ} (prior : l.length ≤ a) (after : Limited b D) :
    t.error l D ≤ ((a:ℝ) + b) / (2:ℝ)^384 := by
  rw [add_div]
  refine add_le_add (work l prior) ?_
  refine le_trans ?_ (evalMean.const t.simulate l _).le
  refine evalMean.mono _ _ fun pub view => ?_
  refine le_trans ?_ (evalMean.const (D view) pub _).le
  refine (after view pub).evalMean_mono ?_
  rintro _ _ ⟨suffix,rfl,h⟩
  rw [totalWork_append,add_sub_cancel_left]
  exact work suffix h

end Forest
end Ironwood.Privacy.Trees
