import Review.Challenges.PointDraw
import Review.Challenges.FoldDraw

/-! Regroup the sender's independent draws for the privacy experiment.
All position and link draws can be held fixed. The three closing tapes
then fix the public sender, leaving a uniform privacy tape. -/
noncomputable section
namespace Review.Fields
open Drift Ironwood Outer Binary Folding Privacy.RS Privacy.RS.Concrete
open Privacy.RS.Query Finset
open scoped Classical BigOperators
set_option synthInstance.maxSize 5000
set_option maxRecDepth 6000
set_option maxHeartbeats 1200000

variable {s : Schedule}

abbrev StageDraw (s : Schedule) := Pins F s.shape × Rolls s s.shape.depth
abbrev Closing (s : Schedule) := ∀ i : Fin s.shape.depth, Payload s i.val
abbrev LinkWeights (s : Schedule) :=
  (Fin s.shape.anchors ⊕ Fin (s.shape.fresh 0) ⊕ Fin s.queries) → F

def probes (x : StageDraw s) : PointDraw.Batch F s := (x.1,fun i => (x.2 i).1)
def closing (x : StageDraw s) : Closing s := fun i => (x.2 i).2
def combine (b : PointDraw.Batch F s) (r : Closing s) : StageDraw s :=
  (b.1,fun i => (b.2 i,r i))

abbrev Three := StageDraw S₁ × StageDraw S₂ × StageDraw S₃
abbrev Winners := Closing S₁ × Closing S₂ × Closing S₃

def points (m : Masks) (α : F) (x : Three) :=
  PointDraw.assemble (m,α,probes x.1,probes x.2.1,probes x.2.2)

def winners (x : Three) : Winners := (closing x.1,closing x.2.1,closing x.2.2)

def regroup : Masks × F × Three ≃ Winners × Draws OOD.count where
  toFun x := (winners x.2.2,points x.1 x.2.1 x.2.2)
  invFun x :=
    let (m,α,a,b,c) := PointDraw.assemble.symm x.2
    (m,α,combine a x.1.1,combine b x.1.2.1,combine c x.1.2.2)
  left_inv x := by
    simp only [points,Equiv.symm_apply_apply]
    rfl
  right_inv := by
    rintro ⟨r,z⟩
    obtain ⟨⟨m,α,a,b,c⟩,rfl⟩ := PointDraw.assemble.surjective z
    simp only [Equiv.symm_apply_apply]
    rfl

theorem regroup_average (pay : Winners → Draws OOD.count → ℝ) :
    (𝔼 m, 𝔼 α, 𝔼 x, pay (winners x) (points m α x)) = 𝔼 r, 𝔼 z, pay r z := by
  have eq := Fintype.expect_equiv regroup
    (fun v => pay (winners v.2.2) (points v.1 v.2.1 v.2.2))
    (fun v => pay v.1 v.2) (fun _ => rfl)
  conv_lhs at eq => rw [← univ_product_univ,expect_product]
  conv_rhs at eq => rw [← univ_product_univ,expect_product]
  refine Eq.trans ?_ eq
  apply expect_congr rfl
  intro m _
  conv_rhs => rw [← univ_product_univ,expect_product]

/-- The last batch comes from the outgoing link. Each other batch
comes from its own successful close. -/
def batches (w : Fin (s.shape.fresh 0) → F) :
    (n : ℕ) → Weights F n (s.shape.fresh n) → Fin (s.shape.fresh n) → F
  | 0, _ => w
  | _+1, v => v

def rounds (r : Closing s) (v : LinkWeights s) : Query.Rounds s :=
  ⟨fun i => (r i).1,
    fun i => batches (s := s) (fun j => v (.inr (.inl j))) i.val (r i).2,
    fun j => v (.inl j),fun j => v (.inr (.inr j))⟩

structure Controls where
  parent : Privacy.Trees.Parent
  samples : Query.Sample S₁ × Query.Sample S₂ × Query.Sample S₃
  left : LinkWeights S₁
  right : LinkWeights S₂

def Controls.sender (k : Controls) (r : Winners) : Query.Sender :=
  ⟨k.parent,k.samples,rounds r.1 k.left,rounds r.2.1 k.right,rounds r.2.2 0⟩

private theorem packed (w : Fin (s.shape.fresh 0) → F) {n : ℕ}
    (v : Weights F n (s.shape.fresh n)) :
    pack (batches (s := s) w n v) n = v := by
  cases n with
  | zero => exact Subsingleton.elim (α := Unit) _ _
  | succ => rfl

def Matches (x : StageDraw s) (a : Stage s) :=
  a.c.anchors = x.1 ∧ a.roll = x.2

private theorem alignedDraws (x : StageDraw s) (a : Stage s) (v : LinkWeights s)
    (r : a.r = rounds (closing x) v) (p : (a.c.anchors,a.c.fresh) = probes x) :
    Matches x a := by
  obtain ⟨entry,fresh⟩ := Prod.mk.inj p
  refine ⟨entry,?_⟩
  funext i
  rw [Stage.roll,a.same,fresh,r]
  exact Prod.ext rfl (Prod.ext rfl (packed (s := s) _ _))

variable (k : Controls) (c : Concrete.Claim) (m : Masks) (α : F)

theorem schedule (x : Three) (codes : Online.Setup := Online.Setup.standard) :
    let o := k.sender (winners x)
    let z := points m α x
    Matches x.1 (first o c z codes) ∧ Matches x.2.1 (second o c z codes) ∧ Matches x.2.2 (third o c z codes) := by
  obtain ⟨a,bc⟩ := Prod.mk.inj
    (PointDraw.blocks m α (probes x.1,probes x.2.1,probes x.2.2))
  obtain ⟨b,d⟩ := Prod.mk.inj bc
  exact ⟨alignedDraws _ _ k.left rfl a,alignedDraws _ _ k.right rfl b,alignedDraws _ _ 0 rfl d⟩

end Review.Fields
