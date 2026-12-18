import Review.Challenges.Simulation
import Review.Challenges.PublicLaw

/-! One call of the outer prover with a fixed inner response. The real
observer receives refusals. On the simulator side only releases contribute
to its score. Both probabilities are unconditional. -/
noncomputable section
namespace Review.Fields
open Drift Ironwood Boundary Outer Binary Folding OuterProof
open Privacy.RS Privacy.RS.Concrete Finset
open FiatShamir.Blake3 (Digest)
open scoped Classical BigOperators
set_option synthInstance.maxSize 5000
set_option maxRecDepth 6500
set_option maxHeartbeats 1500000
open Composition
attribute [local irreducible] Finset.expect

local instance {n k : ℕ} : Nonempty (Weights F n k) := by
  cases n <;> simp only [Weights] <;> infer_instance

variable (parent : Privacy.Trees.Parent) (c : Concrete.Claim) (w : Word)
  (x : Security.Public) (after : Digest → Option Outcome → Algo Online.Oracle Bool)

def failure := 𝔼 s, 𝔼 y, loss ((controls parent s).sender y) c

def simulator := 𝔼 id, 𝔼 s, 𝔼 y, simulate ((controls parent s).sender y) c full x id []
  (fun p => after id (some p))

theorem reorder {I A B C : Type} [Fintype I] [Fintype A] [Fintype B] [Fintype C]
    (f : I → A → B → C → ℝ) :
    (𝔼 i, 𝔼 a, 𝔼 b, 𝔼 d, f i a b d) = 𝔼 a, 𝔼 b, 𝔼 d, 𝔼 i, f i a b d := by
  rw [expect_comm]
  apply expect_congr rfl
  intro a _
  rw [expect_comm]
  exact expect_congr rfl fun _ _ => expect_comm _ _ _

theorem simulateBound (valid : ∀ m, c.claim.holds (w + scatter m))
    (cap : ∀ id y, Reference.maxCalls (after id (some y)) ≤ 2^63) :
    |(𝔼 m, 𝔼 id, 𝔼 s, 𝔼 y, 𝔼 z,
        fieldGame ((controls parent s).sender y) z (w + scatter m) full x id []
          (fun p => after id (some p)) (fun _ _ => c)) -
      simulator parent c x after| ≤ 1 / 2^128 + failure parent c := by
  rw [reorder]
  unfold simulator failure
  refine (OuterProof.average _ _ (fun _ => _) ?_).trans (Fintype.expect_const _).le
  intro id
  rw [← Fintype.expect_const (ι := Choices) (1 / (2:ℝ)^128),← expect_add_distrib]
  apply OuterProof.average
  intro s
  rw [← Fintype.expect_const (ι := Winners) (1 / (2:ℝ)^128),← expect_add_distrib]
  apply OuterProof.average
  intro y
  exact fieldPrivacy _ c w full x id [] _ valid rfl (cap id)

variable (L : Layout) (I : Circuit) (reply : Response × F × F)

def session {A : Type} (start : Algo Online.Oracle A)
    (observe : A → Digest → Option Outcome → Algo Online.Oracle Bool) :=
  let word := fun (_ : A) (r : Masks × Masks × F) => w + scatter r.1
  realView start (fun _ => x) word
    (fun a r => compiled L I (word a r) r.2.1 r.2.2 (fun _ _ => reply)) observe

def attempt := session w x L I reply (.done ()) (fun _ => after)

theorem attemptPrivacy
    (valid : ∀ m, (publicClaim L I reply).claim.holds (w + scatter m))
    (cap : ∀ id y, Reference.maxCalls (after id (some y)) ≤ 2^63) :
    |attempt w x after L I reply - simulator parent (publicClaim L I reply) x after| ≤
      256 / 2^128 + failure parent (publicClaim L I reply) := by
  have h := recoveryFieldBound parent L I (.done ()) (fun _ => x)
    (fun _ m => w + scatter m) (fun _ _ _ _ => reply) (fun _ => after)
  simp only [Algo.expect,Reference.maxCalls,Nat.cast_zero,zero_div,add_zero] at h
  refine (abs_sub_le _ _ _).trans ((add_le_add h
    (simulateBound parent (publicClaim L I reply) w x after valid cap)).trans ?_)
  rw [← add_assoc,← add_div]
  norm_num

end Review.Fields
