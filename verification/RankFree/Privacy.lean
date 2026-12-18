import RankFree.Readings
import RankFree.Suffix

/-! Single outer attempt in the independent challenge and indexed leaf
model. The release decision has no position test. An exceptional choice of
the public basis scalar is charged to privacy, including on publication. -/
noncomputable section
namespace Review.LinkShear
open Ironwood Ironwood.Privacy Privacy.RS Privacy.RS.Offline Privacy.RS.Concrete Query
open Drift.Core Finset
open scoped Classical BigOperators
set_option synthInstance.maxSize 5000
set_option maxRecDepth 6000
set_option maxHeartbeats 360000

variable (o : Query.Sender) (a : F) (c : Claim)
abbrev TapeDraw := Draws OOD.count

structure Pass (z : TapeDraw) : Prop where
  alpha : Draws.alpha z ≠ 0
  suffix : ∀ j, Draws.ordinary z (OOD.checked j) ≠ 1
  carry : OOD.Carried z (plan o a c z)
  first : ∀ i, o.first.r i ≠ 0 ∧ o.first.r i ≠ 1
  second : ∀ i, o.second.r i ≠ 0 ∧ o.second.r i ≠ 1
  third : ∀ i, o.third.r i ≠ 0 ∧ o.third.r i ≠ 1

def release (z : TapeDraw) := decide (Pass o a c z)

theorem solve (ok : covers o a) (free : ∀ r, c.lhs (scatter r) = 0) (z : TapeDraw)
    (pass : Pass o a c z)
    (full : ∀ i, ¬(blocks o a ok i).bad ((blocks o a ok i).inputs (plan o a c) z)) :
    (plan o a c z).Private c := by
  have reg : Offline.FoldChecks (plan o a c z) := by
    constructor <;> simp only [plan,prepare,Fold.install,Fold.attach,Query.Sender.withCodes,
      Query.Sender.stage] <;> first | exact pass.first | exact pass.second | exact pass.third
  have eq := o.equationsFor c (setup a).first (setup a).second reg pass.alpha
  have ord := orderedSetup a
  apply Query.sufficient (p := plan o a c z) ⟨ord.1,ord.2,additive_ordered _ _⟩ free eq
  apply (localZero o a c ok eq).solve _ free eq
  · intro i
    rw [Block.actual_eq _ _ pass.alpha eq]
    exact full i
  intro i
  apply OOD.sourcesOfHigh _ _ (OOD.highOfChecks pass.suffix) pass.carry
  intro s d coins t stage
  cases stage <;> exact ⟨rfl,rfl⟩

theorem exceptionalTape (free : ∀ r, c.lhs (scatter r) = 0) :
    (Draw.uniform TapeDraw).prob (fun z => release o a c z = true ∧ ¬(plan o a c z).Private c) ≤
      13 * ((2:ℝ)^19 / 2^256) + if covers o a then 0 else 1 := by
  let d := Draw.uniform TapeDraw
  by_cases ok : covers o a
  swap
  · rw [ite_eq_right ok]
    exact (d.prob_le_one _).trans (le_add_of_nonneg_left (by positivity))
  rw [ite_eq_left ok,add_zero]
  let fails := fun i z => (blocks o a ok i).bad ((blocks o a ok i).inputs (plan o a c) z)
  have one (i) : d.prob (fails i) ≤ (2:ℝ)^19 / 2^256 :=
    (blocks o a ok i).failure (plan o a c)
  refine le_trans (d.prob_mono ?_) (by simpa using Crossing.unionBound d fails one)
  rintro z _ ⟨pass,h⟩
  by_contra! no
  exact h (solve o a c ok free z (of_decide_eq_true pass) no)

open Ironwood.Composition (Word)

/-- The observer may use the public scalar and the full tape. Fix all
three samples and the fold coins before averaging over the scalar. -/
theorem privacy (abort : ℝ) (x : Word) (valid : ∀ m, c.lhs (x + scatter m) = c.rhs)
    (l : Log (Trees.Oracle F)) (D : F → TapeDraw → View → Trees.Observer F)
    {u v : ℕ} (prior : l.length ≤ u) (cap : ∀ a z y, Trees.Limited v (D a z y)) :
    let d := Draw.uniform TapeDraw
    |(𝔼 a, d.mean (fun z => if release o a c z then
        (plan o a c z).tape.real l (D a z) x else abort)) -
     (𝔼 a, d.mean (fun z => if release o a c z then
        (plan o a c z).tape.simulateFrom l (D a z) c.dummy else abort))| ≤
       Query.error u v + 94 / 2^128 := by
  have clear : c.lhs x = c.rhs := by simpa using valid 0
  have free (r) : c.lhs (scatter r) = 0 := by
    have h := valid r
    rw [map_add,clear] at h
    exact add_left_cancel (h.trans (add_zero _).symm)
  let cost := fun a => Query.error u v + if covers o a then 0 else (1:ℝ)
  refine le_trans (b := 𝔼 a, cost a) ?_ ?_
  · rw [← expect_sub_distrib, abs_le, ← expect_neg_distrib]
    have step (a : F) := (Plan.advantage (Draw.uniform TapeDraw) (plan o a c)
      (release o a c) abort x clear l (D a) prior (cap a)).trans
      (add_le_add (le_refl _) (exceptionalTape o a c free))
    constructor
    · apply expect_le_expect
      intro a _
      simpa only [cost,Query.error,add_assoc] using (abs_le.mp (step a)).1
    apply expect_le_expect
    intro a _
    simpa only [cost,Query.error,add_assoc] using (abs_le.mp (step a)).2
  simp only [cost,expect_add_distrib,Fintype.expect_const]
  exact add_le_add_right (failure o.samples _ _) _

end Review.LinkShear
