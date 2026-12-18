import Review.Protocol.Simulation.FixedDraws

/-! Regroup the independent field samples into one tape per choice of
positions and closing scalar draws. The prefix and log can depend on the bridge draws. -/
noncomputable section
namespace Review.Protocol.Transcript
open Drift Ironwood Boundary Outer Binary Folding Fields OuterProof
open Privacy.RS Privacy.RS.Concrete Finset
open FiatShamir.Blake3 (Digest)
open scoped Classical BigOperators
set_option synthInstance.maxSize 5000
set_option maxRecDepth 6500
set_option maxHeartbeats 1600000

local instance {n k : ℕ} : Nonempty (Weights F n k) := by
  cases n <;> simp only [Weights] <;> infer_instance

variable (parent : Privacy.Trees.Parent) (m : Masks) (α : F) (w : Composition.Word)
  (ids : Trials) (c : Concrete.Claim) (x : Security.Public) (d : Digest) (h : Online.Log)
  (pay : Online.Log → Outcome → ℝ)

theorem fixedLaw (logs : EntryLogs) :
    startScore m α w ids c x d h pay logs =
      𝔼 k, 𝔼 r, fixedDraw (controls parent k) m α w r ids c x d h pay logs := by
  let k := controls parent (Classical.arbitrary Choices)
  let b := Classical.arbitrary (StageDraw S₂)
  let e := Classical.arbitrary (StageDraw S₃)
  rw [startLaw k m α w b e,moveDraws]
  exact regroupLinks (fun s r => fixedDraw (controls parent s) m α w r ids c x d h pay logs)

theorem tapeScore (logs : Masks → F → EntryLogs)
    (score : Masks → F → Online.Log → Outcome → ℝ) :
    (𝔼 m, 𝔼 α, keep (α ≠ 0) (startScore m α w ids c x d h (score m α) (logs m α))) =
    𝔼 k, 𝔼 y, 𝔼 z : TapeDraw,
      keep (Query.Draws.alpha z ≠ 0)
        (fixedDraw (controls parent k) (Query.Draws.weights z) (Query.Draws.alpha z) w (stages y z)
        ids c x d h (score (Query.Draws.weights z) (Query.Draws.alpha z))
          (logs (Query.Draws.weights z) (Query.Draws.alpha z))) := by
  simp only [fun m α => fixedLaw parent m α w ids c x d h (score m α) (logs m α),keepMean]
  conv_lhs =>
    arg 2; ext m
    rw [expect_comm]
  rw [expect_comm]
  apply expect_congr rfl
  intro k _
  rw [← regroup_average]
  simp only [points,stages,PointDraw.weights,PointDraw.alpha,PointDraw.blocks]
  rfl

end Review.Protocol.Transcript
