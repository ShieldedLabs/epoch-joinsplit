import Review.Protocol.Simulation.Comparison

/-! Draw the public prefix independently of the basis scalar. Average over
the scalar only after fixing the public claim, positions and closing draws. -/
noncomputable section
namespace Review.Protocol.Recovery
open Drift Ironwood Boundary Composition Fields Finset Privacy.RS
open Privacy.RS.Concrete (scatter)
open FiatShamir.Blake3 (Digest)
open OuterProof (full average)
open scoped Privacy.Bridge Classical BigOperators
set_option synthInstance.maxSize 5000
set_option maxRecDepth 6500
set_option maxHeartbeats 950000
attribute [local irreducible] Finset.expect full Batching.nonces released SearchTape.draw

open Drift.Folding
local instance {n k : ℕ} : Nonempty (Weights F n k) := by
  cases n <;> simp only [Weights] <;> infer_instance

variable (I : Circuit) (x : Security.Public) (d : Digest) (h : Online.Log)
    (L : Layout) (w : Word) (s : Prefix.Path) (t : Batching.Tape) (after : Follow)
    (parent : Privacy.Trees.Parent)

def realPath :=
  𝔼 k, 𝔼 y, 𝔼 z, actual x h I L w s t after (controls parent k) y d z

def idealPath :=
  𝔼 k, 𝔼 y, 𝔼 z, synthetic x h I L s t after (controls parent k) y d z

theorem masks :
    (𝔼 v, 𝔼 α, Transcript.keep (α ≠ 0) (𝔼 m, pathScore x d h I L (w + scatter m) s t after v α)) =
      realPath I x d h L w s t after parent := by
  simp only [Transcript.keepMean]
  conv_lhs =>
    arg 2; ext v
    rw [expect_comm]
  rw [expect_comm]
  simp only [fun m => disclose x d h I L (w + scatter m) s t after parent]
  exact reorder _

theorem sampleMean (f : Digest → Prefix.Path → Batching.Tape → ℝ) :
    (𝔼 d, Prefix.sample I (f d)) = Prefix.sample I fun a b => 𝔼 d, f d a b := by
  unfold Prefix.sample
  rw [expect_comm]
  apply expect_congr rfl
  intro y _
  rw [InnerSender.releaseMean]
  apply InnerSender.releaseEq
  intro l r
  rw [expect_comm]
  apply expect_congr rfl
  intro u _
  by_cases nz : u ≠ 0
  · simp only [ite_eq_left nz,SearchTape.average]
    rw [expect_comm]
  · simp [nz]

variable (p : Placement.Checked) {n : ℕ} (wit : R1CS.Witness n)

def exposed :=
  Prefix.sample I fun a b => realPath I x d h p.layout (a.word I p wit) a b after parent

def published :=
  Prefix.sample I fun a b => idealPath I x d h p.layout a b after parent

theorem expose :
    (Prefix.paths I fun a v α b => 𝔼 m,
      pathScore x d h I p.layout (a.word I p wit + scatter m) a b after v α) =
      exposed I x d h after parent p wit := by
  unfold Prefix.paths Batching.samples exposed Prefix.sample
  apply expect_congr rfl
  intro y _
  apply InnerSender.releaseEq
  intro l r
  apply expect_congr rfl
  intro u _
  split
  · apply expect_congr rfl
    intro ad _
    simp only [← fun a b => masks I x d h p.layout (Prefix.Path.word I p wit a) a b after parent,
      SearchTape.average]
    apply expect_congr rfl
    intro v _
    apply expect_congr rfl
    intro α _
    apply SearchTape.congr
    intro b _
    unfold Transcript.keep
    congr 1
  · rfl

variable {q : ℕ} (cap : ∀ d out, Reference.maxCalls (after d (some out)) ≤ q)

include cap in
theorem pathUnit :
    |(𝔼 d, exposed I x d h after parent p wit) - 𝔼 d, published I x d h after parent p| ≤ 1 := by
  apply Prefix.uniform; intro d
  apply Prefix.sampleBound I (by norm_num)
  intro a _ b
  iterate 3
    apply Prefix.uniform
    intro _
  exact unit _ _ _ _ _ _ _ _ _ _ _ cap _

include cap in
theorem pathsBound {C : R1CS.ChipCircuit} (kernel : Certified C) (v : R1CS.Witness C.numWords)
    (valid : p.Satisfies C.toInstance kernel.certificate.publicSize x v) (prior : Prefix.Cache h q) :
    |(𝔼 d, exposed (binary kernel.dimensions x) x d h after parent p v) -
      𝔼 d, published (binary kernel.dimensions x) x d h after parent p| ≤ 510 / 2^128 := by
  unfold exposed published
  rw [sampleMean,sampleMean]
  apply Prefix.sampleBound _ (by positivity)
  intro a nz b
  unfold realPath idealPath
  rw [expect_comm]
  conv_lhs => arg 1; rhs; rw [expect_comm]
  apply Prefix.uniform
  intro k
  rw [expect_comm]
  conv_lhs => arg 1; rhs; rw [expect_comm]
  exact tapes _ _ _ _ _ _ _ _ _ cap prior (Prefix.valid p a kernel x v valid nz)

end Review.Protocol.Recovery
