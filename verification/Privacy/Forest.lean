import Privacy.Leaves

/-! Three scalars randomize all three trees. A query names one stage and
one position, so the guessing rate stays at one over the cube of the field size. -/
noncomputable section
namespace Ironwood.Privacy.Trees
open Drift.Probability IdealLeaf Finset
open scoped Classical
variable {F Ω : Type}

structure Forest (F Ω : Type) where
  parent : Parent
  first : Tree F Ω 0 20
  second : Tree F Ω 1 18
  third : Tree F Ω 2 17

abbrev View := Opening 20 × Opening 18 × Opening 17
abbrev Observer (F : Type) := View → PAlgo (Oracle F) Bool

namespace Forest
variable (t : Forest F Ω)

def commit (r : Ω) : PAlgo (Oracle F) View := do
  let x ← t.first.commit t.parent r
  let y ← t.second.commit t.parent r
  let z ← t.third.commit t.parent r
  pure (x,y,z)

def simulate : PAlgo (Oracle F) View := do
  let x ← t.first.simulate t.parent
  let y ← t.second.simulate t.parent
  let z ← t.third.simulate t.parent
  pure (x,y,z)

def secret (r : Ω) := t.first.secret r ∪ (t.second.secret r ∪ t.third.secret r)

private theorem scope (k : Oracles.Key (Oracle F)) (r : Ω) :
    (k.2.1 = 0 → (k ∈ t.secret r ↔ k ∈ t.first.secret r)) ∧
    (k.2.1 = 1 → (k ∈ t.secret r ↔ k ∈ t.second.secret r)) ∧
    (k.2.1 ≠ 0 → k.2.1 ≠ 1 → (k ∈ t.secret r ↔ k ∈ t.third.secret r)) := by
  have a := t.first.label (r := r) (k := k)
  have b := t.second.label (r := r) (k := k)
  have c := t.third.label (r := r) (k := k)
  simp only [secret,mem_union]
  grind

theorem hides (r : Ω) : HidesP (t.secret r) (t.secret r) (t.commit r) t.simulate := by
  have a := t.first.hides t.parent r (fun k => (t.scope k r).1)
  have b := t.second.hides t.parent r (fun k => (t.scope k r).2.1)
  have c := t.third.hides t.parent r (fun k h => (t.scope k r).2.2 (by omega) (by omega))
  refine HidesP.bind a (fun x => ?_) (subset_union_right) (disjoint_union_right.mpr
    ⟨t.first.disjoint t.second (by decide) r,t.first.disjoint t.third (by decide) r⟩)
  exact HidesP.bind b (fun y => HidesP.map c (fun z => (x,y,z)))
    (Subset.trans subset_union_right subset_union_right) (t.second.disjoint t.third (by decide) r)

variable [Fintype F]

structure Safe (draw : Draw Ω) : Prop where
  first : t.first.Rare draw
  second : t.second.Rare draw
  third : t.third.Rare draw

def rate (_ : (Oracle F).Idx) : ℝ := 1 / (Fintype.card F : ℝ)^3

theorem guessing {draw : Draw Ω} (safe : t.Safe draw) (i : (Oracle F).Idx)
    (x : (Oracle F).In i) :
    draw.prob (fun r => (⟨i,x⟩ : Oracles.Key (Oracle F)) ∈ t.secret r) ≤ rate (F := F) i := by
  let k : Oracles.Key (Oracle F) := ⟨i,x⟩
  by_cases a : k.2.1 = 0
  · exact (draw.prob_mono fun r _ => ((t.scope k r).1 a).mp).trans (safe.first k)
  by_cases b : k.2.1 = 1
  · exact (draw.prob_mono fun r _ => ((t.scope k r).2.1 b).mp).trans (safe.second k)
  exact (draw.prob_mono fun r _ => ((t.scope k r).2.2 a b).mp).trans (safe.third k)

def error (l : Log (Oracle F)) (D : Observer F) :=
  totalWork rate l + evalMean t.simulate l (fun pub fin => evalMean (D fin) pub fun post _ =>
    totalWork rate post - totalWork rate pub)

theorem hide {draw : Draw Ω} (safe : t.Safe draw)
    (l : Log (Oracle F)) (D : Observer F) :
    |draw.mean (fun r => evalProb (t.commit r >>= D) l (fun _ b => b = true)) -
      evalProb (t.simulate >>= D) l (fun _ b => b = true)| ≤ t.error l D := by
  simpa only [← SimAlgo.ofPAlgo_bind, evalSimProb_ofPAlgo, evalSimMean.ofPAlgo_eq, error] using
    Hides.average draw t.secret (fun r => SimAlgo.ofPAlgo (t.commit r))
      (SimAlgo.ofPAlgo t.simulate) (fun r _ => t.hides r) rate (t.guessing safe) l
      (fun a => SimAlgo.ofPAlgo (D a))

end Forest
end Ironwood.Privacy.Trees
