import Review.Sender.BridgeTape
import Review.Simulation.PrefixMove
import Review.Challenges.RecoveryDraw

/-! Fix the public prefix before averaging the outer mask. The only
remaining dependence of the bridge proof and trial log on that mask is
through the weighted sum disclosed by the outer field view. -/
noncomputable section
namespace Review.Prefix
open Drift Ironwood Boundary Composition Fields Finset Privacy.RS Privacy.Bridge
open Privacy.RS.Concrete (scatter)
open scoped Classical BigOperators
set_option synthInstance.maxSize 5000
set_option maxRecDepth 6000
set_option maxHeartbeats 500000
attribute [local irreducible] InnerSender.send InnerSender.simulate Batching.send Batching.simulate
attribute [local irreducible] Batching.nonces released Finset.expect

structure Path where
  y : Seeds
  history : InnerCheck.History
  msg : InnerProof
  inner : InnerTape
  u : F
  ad : Batching.Pair

variable (I : Circuit) (p : Placement.Checked) {n : ℕ} (w : R1CS.Witness n) (s : Path)
  (weights : Masks) (α : F) (t : Batching.Tape)

def Path.claim (L : Layout) :=
  publicClaim L I (reply s.inner s.u s.ad.1 s.ad.2 I s.y)

def Path.word :=
  p.rsWord w (Privacy.Bridge.read (s.inner.clear I (p.rsBits w)) (s.inner.plan I) s.u s.y)

def Path.batch (μ : F) :=
  Batching.batch (s.inner.plan I s.y.1) s.y.2 s.u s.ad weights μ

def Path.resume (μ : F) (pay : Score) :=
  let b := s.batch I weights μ
  pay s.history s.msg (Batching.recorded b weights α t) ⟨b,t.winner,α⟩

/-- On every public prefix the equation checked by the outer verifier
is precisely the mixed equation of the privacy proof. -/
theorem compiled (m : Masks) :
    let b := s.batch I weights (Outer.Equation.dot (scatter weights) (scatter m))
    p.layout.claim I b α =
      Fields.mixed weights α (s.word I p w + scatter m) (s.claim I p.layout) := by
  intro b
  unfold Fields.mixed Path.word
  rw [Batching.weighted]
  exact Concrete.PublicTape.mixedClaim p.layout I (Privacy.Bridge.response (s.inner.plan I) s.u s.y)
    s.ad.1 s.ad.2 weights α _

theorem valid {C : R1CS.ChipCircuit} (kernel : Certified C) (x : Security.Public)
    (wit : R1CS.Witness C.numWords)
    (sat : p.Satisfies C.toInstance kernel.certificate.publicSize x wit)
    (nz : s.u ≠ 0) (m : Masks) :
    let J := binary kernel.dimensions x
    (s.claim J p.layout).claim.holds (s.word J p wit + scatter m) := by
  intro J
  let clear := s.inner.clear J (p.rsBits wit)
  let plan := s.inner.plan J
  let r := Privacy.Bridge.read clear plan s.u s.y
  have eq : Privacy.Bridge.send clear plan s.u r = s.y :=
    (Privacy.Bridge.exchange clear plan nz).apply_symm_apply s.y
  have ok := solves p x s.inner s.u s.ad.1 s.ad.2 kernel wit sat r m
  change (publicClaim p.layout J (reply s.inner s.u s.ad.1 s.ad.2 J
    (Privacy.Bridge.send clear plan s.u r))).claim.holds (p.rsWord wit r + scatter m) at ok
  rw [eq] at ok
  exact ok

def paths (pay : Path → Masks → F → Batching.Tape → ℝ) :=
  𝔼 y : Seeds, released (InnerSender.simulate I y.1) fun l v =>
    Batching.samples Batching.nonces fun u ad => pay ⟨y,l,v.1,v.2,u,ad⟩

theorem reorderThree {A B D : Type} [Fintype A] [Fintype B] [Fintype D] (f : A → B → D → ℝ) :
    (𝔼 a, 𝔼 b, 𝔼 d, f a b d) = 𝔼 d, 𝔼 b, 𝔼 a, f a b d := by
  rw [expect_comm]
  conv_rhs => rw [expect_comm]
  exact expect_congr rfl fun _ _ => expect_comm _ _ _

theorem maskLast (pay : Word → Score) :
    (𝔼 m, coupled I m (p.rsBits w) fun r => pay (p.rsWord w r + scatter m)) =
      paths I fun a v z i => 𝔼 m,
        a.resume I v z i (Outer.Equation.dot (scatter v) (a.word I p w + scatter m))
          (pay (a.word I p w + scatter m)) := by
  unfold coupled paths
  rw [expect_comm]
  simp only [InnerSender.releaseMean,Batching.factor,Batching.samplesMean,Path.word,Batching.weighted]
  rfl

end Review.Prefix
