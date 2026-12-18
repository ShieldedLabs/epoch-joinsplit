import Review.Rank.Availability
import Review.Rank.PriorPrivacy
import Review.Challenges.JointComplete

/-! Both sides use the same outer prover and public release rule.
The simulator samples the inner message uniformly and solves a single
public equation. Only the acceptance bound charges position failures. -/
noncomputable section
namespace Review.Fields.Guard
open Drift Ironwood Boundary Outer Binary Folding OuterProof
open Privacy.RS Privacy.RS.Concrete Finset
open FiatShamir.Blake3 (Digest)
open scoped Classical BigOperators
set_option synthInstance.maxSize 5000
set_option maxRecDepth 4000
set_option maxHeartbeats 100000
open Composition Privacy.Bridge
attribute [local irreducible] Finset.expect

variable {C : R1CS.ChipCircuit} (dims : Dimensions C) (p : Placement.Checked)
  (x : Security.Public) (inner : InnerTape) (u a d : F)
  {A : Type} (start : Algo Online.Oracle A)
  (after : Seeds → A → Digest → Option Outcome → Algo Online.Oracle Bool)

def simulateJoint :=
  let I := binary dims x
  𝔼 y : Seeds,
    let msg := reply inner u a d I y
    session (publicClaim p.layout I msg).dummy x p.layout I msg start (fun t => guarded (after y t))

def Joint (width : C.publicWords = 26) :=
  ∀ (p : Placement.Checked) (x : Security.Public) (w : R1CS.Witness C.numWords),
    Placement.covers p.data C →
    C.Satisfies (R1CS.Circuit.JoinSplit.Public.packFor width x) w →
    (∀ r m (draw : Online.Stamp → Online.EntryPin → Challenges) (h : Online.Log),
      (𝔼 weights, 𝔼 α, 𝔼 id,
        let claim := honestClaim dims p x w r m fun s t => {draw s t with weights, alpha := α}
        (prove full (p.rsWord w r + scatter m) claim x id >>= fun z =>
          Check.need (release (some z)) >>= fun y => verifier y.1 y.2).run.expect h
          (fun _ out => if out.isSome then 0 else 1)) ≤
          9216 / 100000 + (h.length : ℝ) / 2^256) ∧
    ∀ (inner : InnerTape) (u a d : F), u ≠ 0 →
    ∀ {A : Type} (start : Algo Online.Oracle A)
      (after : Seeds → A → Digest → Option Outcome → Algo Online.Oracle Bool),
      (∀ y id out, Reference.maxCalls (start.bind fun t => after y t id out) ≤ 2^63) →
      |realJoint dims p x inner u a d start (fun y t => guarded (after y t)) w -
        simulateJoint dims p x inner u a d start after| ≤ 7560 / 2^128

private theorem replay (w : Word) (claim : Online.Stamp → Online.EntryPin → Boundary.Claim)
    (id : Digest) (h : Online.Log)
    (honest : ∀ (a : Online.Stamp) (points : Pins F First.shape),
      let c := claim a ⟨points,fun i => Binary.eval (points i) w⟩
      c.holds w ∧ c.quadratic = 0) :
    (prove full w claim x id >>= fun z =>
      Check.need (release (some z)) >>= fun y => verifier y.1 y.2).run.expect h
        (fun _ out => if out.isSome then 0 else 1) =
      (prove full w claim x id).run.expect h rejected := by
  dsimp only [Bind.bind,Check.bind]
  apply Algo.expect_bind_of_replay (prove full w claim x id).run
  rintro t (_|⟨s,p⟩) hit
  · rfl
  obtain ⟨out,ok⟩ := honestReplay w claim x (h ++ t) id s p honest hit
  have eq := Algo.expect_of_replay (verifier s p).run _ (some out) ok
    (fun _ y => if y.isSome then 0 else 1)
  change (Check.need (release (some (s,p))) >>= fun y => verifier y.1 y.2).run.expect _ _ =
    rejected _ (some (s,p))
  by_cases good : Allowed p.stages
  · simp only [rejected,release,Option.filter,good,decide_true,ite_true]
    exact eq
  simp only [rejected,release,Option.filter,good,decide_false,Bool.false_eq_true,ite_false]
  rfl

theorem joint (kernel : Certified C) : Joint kernel.dimensions kernel.certificate.publicSize := by
  intro p x w covers sat
  let I := binary kernel.dimensions x
  constructor
  · intro r m draw h
    let bridge : Fields.Bridge := fun s t =>
      let k := draw s t
      let y := Privacy.Bridge.send (k.inner.clear I (p.rsBits w)) (k.inner.plan I) k.u r
      publicClaim p.layout I (reply k.inner k.u k.a k.d I y)
    refine le_trans ?_ ((availability (p.rsWord w r + scatter m) x h bridge).trans (Tests.honestBound _))
    apply expect_le_expect; intro weights _
    apply expect_le_expect; intro α _
    apply expect_le_expect; intro id _
    have eq : honestClaim kernel.dimensions p x w r m (fun s t => {draw s t with weights, alpha := α}) =
        fun s t => mixed weights α (p.rsWord w r + scatter m) (bridge s t) := by
      funext s t
      unfold honestClaim
      dsimp only
      rw [compiled_eq]
      rfl
    dsimp only
    rw [eq]
    apply le_of_eq
    apply replay
    intro s points
    exact ⟨mixedValid _ _ _ _ (solves p x _ _ _ _ kernel w (p.of_cover kernel x w covers sat) r m),rfl⟩
  intro inner u a d nz A start after cap
  let perm := exchange (inner.clear I (p.rsBits w)) (inner.plan I) nz
  unfold realJoint simulateJoint
  dsimp only
  apply permute perm
  intro r
  exact adaptive (p.rsWord w r) x p.layout I (reply inner u a d I (perm r))
    start (after (perm r)) (cap (perm r)) (solves p x inner u a d kernel w (p.of_cover kernel x w covers sat) r)

end Review.Fields.Guard
