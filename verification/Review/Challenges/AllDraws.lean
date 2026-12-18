import Review.Challenges.FixedDraw

/-! The field challenges have a product distribution. Draw all positions
and link weights first, independently of the three stage tapes. No
arbitrary completion of the challenge plan appears in this law. -/
noncomputable section
namespace Review.Fields
open Drift Ironwood Boundary Outer Binary Folding OuterProof
open Privacy.RS Privacy.RS.Concrete Finset
open FiatShamir.Blake3 (Digest)
open scoped Classical BigOperators
set_option synthInstance.maxSize 5000
set_option maxRecDepth 6500
set_option maxHeartbeats 1500000

abbrev Choices := (Query.Sample S₁ × Query.Sample S₂ × Query.Sample S₃) ×
  LinkWeights S₁ × LinkWeights S₂

def controls (parent : Privacy.Trees.Parent) (s : Choices) : Controls :=
  ⟨parent,s.1,s.2.1,s.2.2⟩

private theorem regroupLinks {A B C I J K U V : Type}
    [Fintype A] [Fintype B] [Fintype C] [Fintype I] [Fintype J] [Fintype K]
    [Fintype U] [Fintype V] (pay : ((I × J × K) × U × V) → A × B × C → ℝ) :
    (𝔼 a, 𝔼 i, 𝔼 f, 𝔼 b, 𝔼 j, 𝔼 g, 𝔼 c, 𝔼 k, pay ((i,j,k),f,g) (a,b,c)) =
      𝔼 s, 𝔼 x, pay s x := by
  let e : (A × I × U × B × J × V × C × K) ≃ ((I × J × K) × U × V) × (A × B × C) :=
    { toFun := fun (a,i,f,b,j,g,c,k) => (((i,j,k),f,g),a,b,c)
      invFun := fun (((i,j,k),f,g),a,b,c) => (a,i,f,b,j,g,c,k)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have h := Fintype.expect_equiv e (fun x => pay (e x).1 (e x).2)
    (fun y => pay y.1 y.2) (fun _ => rfl)
  conv_rhs at h => rw [← univ_product_univ,expect_product]
  refine Eq.trans ?_ h
  conv_rhs => simp only [← univ_product_univ,expect_product]
  rfl

local instance {n k : ℕ} : Nonempty (Weights F n k) := by
  cases n <;> simp only [Weights] <;> infer_instance

variable (parent : Privacy.Trees.Parent) (m : Masks) (α : F) (w : Composition.Word)
  (ids : Trials) (bridge : Online.Stamp → Online.EntryPin → Concrete.Claim)
  (publicInput : Security.Public) (id : Digest) (h : Online.Log)
  (pay : Online.Log → Statement × OuterProof.Proof → ℝ)

theorem fixedLaw (logs : EntryLogs) (claim : Online.Stamp → Online.EntryPin → Boundary.Claim)
    (eq : ∀ a p, claim a (pin w p) = mixed m α w (bridge a (pin w p))) :
    outerScore w ids publicInput id h pay logs claim =
      𝔼 s, 𝔼 x, fixedDraw (controls parent s) m α w x ids bridge publicInput id h pay logs := by
  let k := controls parent (Classical.arbitrary Choices)
  let b := Classical.arbitrary (StageDraw S₂)
  let d := Classical.arbitrary (StageDraw S₃)
  rw [scoreLaw k m α w b d ids bridge publicInput id h pay logs claim eq,
      moveDraws k m α w ids bridge publicInput id h pay logs b d]
  exact regroupLinks (fun s x => fixedDraw (controls parent s) m α w x ids bridge publicInput id h pay logs)

open Query

/-- Recover each sender stage's local draws from the public closing
scalars and the single uniform tape used in the privacy experiment. -/
def stages (r : Winners) (z : Draws OOD.count) : Three :=
  let b := PointDraw.unpack (Draws.ordinary z)
  (combine b.1 r.1,combine b.2.1 r.2.1,combine b.2.2 r.2.2)

theorem recover (r : Winners) (z : Draws OOD.count) :
    winners (stages r z) = r ∧ points (Draws.weights z) (Draws.alpha z) (stages r z) = z := by
  obtain ⟨⟨m,α,a,b,c⟩,rfl⟩ := PointDraw.assemble.surjective z
  simp only [stages,PointDraw.weights,PointDraw.alpha,PointDraw.blocks]
  exact ⟨rfl,rfl⟩

theorem tapeScore (logs : Masks → F → EntryLogs)
    (score : Masks → F → Online.Log → Statement × OuterProof.Proof → ℝ)
    (claim : Masks → F → Online.Stamp → Online.EntryPin → Boundary.Claim)
    (eq : ∀ m α a p, claim m α a (pin w p) = mixed m α w (bridge a (pin w p))) :
    (𝔼 m, 𝔼 α, outerScore w ids publicInput id h (score m α) (logs m α) (claim m α)) =
    𝔼 s, 𝔼 r, 𝔼 z : Draws OOD.count,
      fixedDraw (controls parent s) (Draws.weights z) (Draws.alpha z) w (stages r z)
        ids bridge publicInput id h (score (Draws.weights z) (Draws.alpha z)) (logs (Draws.weights z) (Draws.alpha z)) := by
  simp only [fun m α => fixedLaw parent m α w ids bridge publicInput id h (score m α) (logs m α) (claim m α) (eq m α)]
  conv_lhs =>
    arg 2; ext m
    rw [expect_comm]
  rw [expect_comm]
  apply expect_congr rfl
  intro s _
  rw [← regroup_average]
  simp only [points,stages,PointDraw.weights,PointDraw.alpha,PointDraw.blocks]
  rfl

theorem tapeLaw (claim : Masks → F → Online.Stamp → Online.EntryPin → Boundary.Claim)
    (eq : ∀ m α a p, claim m α a (pin w p) = mixed m α w (bridge a (pin w p))) :
    (𝔼 m, 𝔼 α, seen (prove ids w (claim m α) publicInput id) h pay) =
    𝔼 s, 𝔼 r, 𝔼 z : Draws OOD.count,
      fixedDraw (controls parent s) (Draws.weights z) (Draws.alpha z) w (stages r z)
        ids bridge publicInput id h pay .empty := by
  simp only [standaloneScore]
  exact tapeScore parent w ids bridge publicInput id h (fun _ _ => .empty) (fun _ _ => pay) claim eq

end Review.Fields
