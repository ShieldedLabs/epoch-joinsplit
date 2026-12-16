import Privacy.Forest
import Ironwood.Inner.Tower

/-! Count the fresh queries before the commitment and after it. The
simulator's own queries do not spend the observer's allowance. -/
noncomputable section
namespace Ironwood.Privacy.Trees
open Drift.Core Drift.Core.Merkle Ironwood.Inner
open scoped Classical

def Limited (q : ℕ) (D : Observer GF128) :=
  ∀ view pub, EveryLeaf (D view) pub fun post _ =>
    ∃ suffix, post = pub ++ suffix ∧ suffix.length ≤ q

namespace Forest

private theorem maximum : (hash GF128).pMax = ((2:ℝ)^256)⁻¹ := by
  change (Fintype.card Digest : ℝ)⁻¹ = _
  norm_num [Digest]

set_option maxHeartbeats 800000 in
theorem collisions : statistical GF128 ≤ 1 / (2:ℝ)^128 := by
  norm_num [statistical,hop1Err,treeCleanErr,maximum]

theorem work (l : Log (Oracle GF128)) {q : ℕ} (h : l.length ≤ q) :
    totalWork (rate GF128) l ≤ q / (2:ℝ)^128 := by
  have step (i : (Oracle GF128).Idx) : rate GF128 i ≤ 1 / (2:ℝ)^128 := by
    cases i <;> norm_num [rate,leafRate,nodes,maximum,card_gf128]
  refine le_trans (b := (l.length:ℝ) / 2^128) ?_ (by gcongr)
  clear h
  induction l with
  | nil => simp [totalWork]
  | cons a l ih =>
    change rate GF128 a.idx + totalWork (rate GF128) l ≤ _
    rw [List.length_cons,Nat.cast_add,Nat.cast_one,add_div,add_comm]
    exact add_le_add ih (step a.idx)

theorem price {Ω : Type} (t : Forest GF128 Ω) (l : Log (Oracle GF128))
    (D : Observer GF128) {a b : ℕ} (prior : l.length ≤ a) (after : Limited b D) :
    t.error l D ≤ (1 + a + b) / (2:ℝ)^128 := by
  rw [add_div,add_div]
  refine add_le_add (add_le_add collisions (work l prior)) ?_
  refine le_trans ?_ (evalSimMean.const t.simulate l _).le
  refine evalSimMean.mono _ _ fun pub view => ?_
  refine le_trans ?_ (evalMean.const (D view) pub _).le
  refine (after view pub).evalMean_mono ?_
  rintro _ _ ⟨suffix,rfl,h⟩
  rw [totalWork_append,add_sub_cancel_left]
  exact work suffix h

end Forest
end Ironwood.Privacy.Trees
