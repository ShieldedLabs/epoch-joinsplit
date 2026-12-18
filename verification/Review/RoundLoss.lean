import Review.PointLoss

/-! Each of the thirteen closing scalars must avoid zero and one.
Each inherited reading excludes at most one value of its closing
scalar. Positions are fixed before we average over those scalars. -/
noncomputable section
namespace Review.Fields.Tests
open DriftLab Ironwood Boundary Outer Binary Folding OuterProof
open Privacy.RS Privacy.RS.Concrete Finset
open FiatShamir.Blake3 (Digest)
open scoped Classical BigOperators
set_option synthInstance.maxSize 5000
set_option maxRecDepth 4000
set_option maxHeartbeats 240000
open Query DriftLab.Coding
attribute [local irreducible] Finset.expect
local instance {n k : ℕ} : Nonempty (Weights F n k) := by
  cases n <;> simp only [Weights] <;> infer_instance

private theorem affine (x : F) : Bound (fun r : F => (1+x)*r ≠ x) 1 := by
  apply (Bound.avoid (x/(1+x))).weaken
  intro r ok eq
  by_cases nz : 1+x = 0
  · rw [nz,zero_mul] at eq
    rw [← eq,add_zero] at nz
    exact one_ne_zero nz
  exact ok ((eq_div_iff nz).mpr (by rw [mul_comm,eq]))

theorem closes (s : Schedule) :
    Bound (fun y : Closing s => ∀ i, (y i).1 ≠ 0 ∧ (y i).1 ≠ 1) (s.shape.depth * 2) := by
  have h := Bound.all (fun i => fun y : Closing s => (y i).1 ≠ 0 ∧ (y i).1 ≠ 1)
    (fun i => Bound.atIndex (D := fun i : Fin s.shape.depth => Payload s i.val) i
      ((Bound.avoid 0).both (Bound.avoid 1)).left)
  rwa [Fintype.card_fin] at h

private theorem projects {s t : Schedule} (old : Concrete.Coins s)
    (j : Fin t.shape.depth) (fit : s.shape.m ≤ s.logN) (pos : 0 < s.shape.m) :
    Bound (fun y : Closing t => Query.Sender.projects old (y j).1 fit pos) s.queries := by
  let poly := Outer.RS.Additive.factor old.code.points fit ⟨0,pos⟩
  let x := fun i => poly.eval (old.code.points (old.sample i))
  have h := Bound.all (fun i => fun y : Closing t => (1+x i)*(y j).1 ≠ x i)
    (fun i => Bound.atIndex (D := fun k : Fin t.shape.depth => Payload t k.val) j (affine (x i)).left)
  rwa [Fintype.card_fin,mul_one] at h

variable (k : Controls) (c : Concrete.Claim)

private theorem folds :
    Bound (fun y : Winners => ∀ z, let p := (k.sender y).plan c z
      Query.Sender.projects p.first (p.second.r ⟨3,by decide⟩) (by decide) (by decide) ∧
      Query.Sender.projects p.second (p.third.r ⟨4,by decide⟩) (by decide) (by decide) ∧
      (∀ i, p.first.r i ≠ 0 ∧ p.first.r i ≠ 1) ∧
      (∀ i, p.second.r i ≠ 0 ∧ p.second.r i ≠ 1) ∧
      (∀ i, p.third.r i ≠ 0 ∧ p.third.r i ≠ 1)) 120 := by
  let p := (k.sender (Classical.arbitrary Winners)).plan c 0
  have a := projects (t := S₂) p.first ⟨3,by decide⟩ (by decide) (by decide)
  have b := projects (t := S₃) p.second ⟨4,by decide⟩ (by decide) (by decide)
  have h :=
    Bound.both (Bound.left (B := Closing S₂ × Closing S₃) (closes S₁))
      ((a.both (closes S₂)).left.both (b.both (closes S₃)).right).right
  refine h.weaken ?_
  rintro y ⟨one,⟨mid,two⟩,last,three⟩ z
  refine ⟨Fields.projects mid ?_ ?_ ?_, Fields.projects last ?_ ?_ ?_,
    nontrivial one ?_, nontrivial two ?_, nontrivial three ?_⟩
  all_goals simp only [p,Query.Sender.plan,prepare,Fold.install,Fold.attach,
    Query.Sender.base,Query.Sender.withCodes,Query.Sender.stage,Controls.sender,rounds]

theorem conditional {A B : Type} [Fintype A] [Fintype B] [Nonempty A] [Nonempty B]
    {P : A → Prop} {Q : A → B → Prop} {n m : ℕ}
    (p : Bound P n) (q : ∀ a, Bound (Q a) m) :
    Bound (fun v : A × B => P v.1 ∧ Q v.1 v.2) (n+m) := by
  apply p.left.both
  unfold Bound
  rw [← univ_product_univ,expect_product]
  exact expect_le univ_nonempty fun a _ => q a

theorem regular (eligible : Query.Sender.Eligible k.samples) :
    (𝔼 y, loss (k.sender y) c) ≤ 1434 / 2^128 := by
  have h : Bound (fun v : Winners × Draws OOD.count => (k.sender v.1).Pass c v.2) 1434 := by
    refine (conditional (folds k c) (fun y => points (k.sender y) c)).weaken ?_
    rintro ⟨y,z⟩ ⟨all,alpha,pts,head⟩
    obtain ⟨mid,last,one,two,three⟩ := all z
    exact ⟨eligible,mid,last,alpha,pts,⟨head,one,two,three⟩⟩
  unfold Bound at h
  rw [← univ_product_univ,expect_product,Nat.cast_ofNat] at h
  refine le_trans ?_ h
  apply expect_le_expect
  intro y _
  apply expect_le_expect
  intro z _
  by_cases ok : (k.sender y).Pass c z <;> simp [Query.Sender.release,miss,ok]

def positionLoss := 𝔼 xs : Positions, miss (Query.Sender.Eligible xs)

theorem positionLoss_eq : positionLoss = 𝔼 s : Choices, miss (Query.Sender.Eligible s.1) := by
  rw [← univ_product_univ,expect_product]
  simp only [Fintype.expect_const,positionLoss]

theorem testLoss_le : testLoss ≤ 1634 / 2^128 + positionLoss := by
  rw [positionLoss_eq,← Fintype.expect_const (ι := Choices) (1634 / (2:ℝ)^128),← expect_add_distrib]
  unfold testLoss failure
  apply expect_le_expect
  intro s _
  by_cases ok : Query.Sender.Eligible s.1
  · simp only [miss,ok,not_true,ite_false,add_zero]
    refine le_trans (b := 1434 / (2:ℝ)^128) ?_ (by norm_num)
    exact regular _ _ ok
  simp only [miss,ok,not_false_eq_true,ite_true]
  refine le_trans (b := (1:ℝ)) ?_ (by norm_num)
  apply expect_le univ_nonempty
  intro y _
  unfold loss
  apply expect_le univ_nonempty
  intro z _
  split <;> simp

end Review.Fields.Tests
