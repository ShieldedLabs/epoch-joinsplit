import Review.Challenges.AllDraws
import Review.Outer.Observer
import Privacy.RSEndToEnd

/-! Use the equation compiled by the Recovery verifier. This step is
conditional on the inner message and the bridge challenges being supplied
by the caller. It does not simulate them or sample their oracle calls. -/
noncomputable section
namespace Review.Fields
open Drift Ironwood Boundary Outer OuterProof Composition
open Privacy.RS Privacy.RS.Concrete Finset
open FiatShamir.Blake3 (Digest)
open scoped Classical BigOperators
set_option synthInstance.maxSize 5000
set_option maxRecDepth 6500
set_option maxHeartbeats 1500000

variable (L : Layout) (I : Circuit)

/-- Only the response and the two mixing scalars cross this boundary. -/
abbrev Message := Online.Stamp → Online.EntryPin → Response × F × F

def compiled (w : Word) (m : Masks) (α : F) (msg : Message) (a : Online.Stamp)
    (p : Online.EntryPin) :=
  let (r,s,t) := msg a p
  L.claim I ⟨r,s,t,scatter m,Equation.dot (scatter m) w⟩ α

def publicClaim (reply : Response × F × F) : Concrete.Claim :=
  let f := L.mixed I reply.1 reply.2.1 reply.2.2
  ⟨Equation.dot f.coeff,f.offset⟩

def equation (msg : Message) := fun a p => publicClaim L I (msg a p)

/-- Specializing the response to the public inner tape recovers the
exact affine claim used by the joint privacy experiment. -/
theorem publicEquation (e : PublicTape) (y : Privacy.Bridge.Seeds)
    (a : Online.Stamp) (p : Online.EntryPin) :
    equation L I (fun _ _ => (Privacy.Bridge.response (e.inner.plan I) e.u y,e.a,e.d)) a p =
      e.claim L I y := rfl

theorem compiled_eq (w : Word) (m : Masks) (α : F) (msg : Message)
    (a : Online.Stamp) (p : Online.EntryPin) :
    compiled L I w m α msg a p = mixed m α w (equation L I msg a p) :=
  PublicTape.mixedClaim L I (msg a p).1 (msg a p).2.1 (msg a p).2.2 m α
    (Equation.dot (scatter m) w)

variable {A M : Type} [Fintype M] [Nonempty M]
  (start : Algo Online.Oracle A) (publicInput : A → Security.Public)
  (word : A → M → Word) (m : A → M → Masks) (α : A → M → F) (msg : A → M → Message)
  (observe : A → Digest → Option (Statement × OuterProof.Proof) → Algo Online.Oracle Bool)

/-- Include adaptive calls on either side of one honest outer attempt.
The comparison pays for all refusals, without conditioning on success.
Both sides still use the same private word. -/
theorem recoveryDrawBound (k : Controls) (b : StageDraw S₂) (d : StageDraw S₃) :
    let claim := fun a r => compiled L I (word a r) (m a r) (α a r) (msg a r)
    |realView start publicInput word claim observe -
      (start.expect [] fun h a => 𝔼 r, 𝔼 id,
        proverDraws k (m a r) (α a r) (word a r) b d full
          (equation L I (msg a r)) (publicInput a) id h (fun l z =>
            (observe a id (some z)).expect l fun _ yes => if yes then 1 else 0) .empty)| ≤
      255 / 2^128 + (Reference.maxCalls start : ℝ) / 2^256 := by
  intro claim
  refine le_trans (le_of_eq ?_) (observerBound start publicInput word claim observe)
  unfold releasedView
  apply congrArg abs
  apply congrArg
  apply congrArg
  funext h a
  apply expect_congr rfl
  intro r _
  apply expect_congr rfl
  intro id _
  exact (proverLaw k (m a r) (α a r) (word a r) b d full
    (equation L I (msg a r)) (publicInput a) id h
    (fun l z => (observe a id (some z)).expect l fun _ yes => if yes then 1 else 0)
    (claim a r) (fun stamp p => compiled_eq L I _ _ _ _ stamp (pin (word a r) p))).symm

/-- With uniform mask coefficients and multiplier supplied to the
outer prover, the comparison uses exactly one independent privacy tape.
The inner response can still depend on the stamp and entry evaluations. -/
theorem recoveryTapeBound (parent : Privacy.Trees.Parent) :
    let word' := fun a (r : M × Masks × F) => word a r.1
    let claim := fun a (r : M × Masks × F) =>
      compiled L I (word' a r) r.2.1 r.2.2 (msg a r.1)
    |realView start publicInput word' claim observe -
      (start.expect [] fun h a => 𝔼 r, 𝔼 id, 𝔼 s, 𝔼 y, 𝔼 z : Query.Draws Query.OOD.count,
        fixedDraw (controls parent s) (Query.Draws.weights z) (Query.Draws.alpha z)
          (word a r) (stages y z) full (equation L I (msg a r)) (publicInput a) id h (fun l p =>
            (observe a id (some p)).expect l fun _ yes => if yes then 1 else 0) .empty)| ≤
      255 / 2^128 + (Reference.maxCalls start : ℝ) / 2^256 := by
  intro word' claim
  refine le_trans (le_of_eq ?_) (observerBound start publicInput word' claim observe)
  unfold releasedView
  apply congrArg abs
  apply congrArg
  apply congrArg
  funext h a
  conv_rhs => rw [← univ_product_univ,expect_product]
  apply expect_congr rfl
  intro r _
  conv_rhs =>
    rw [expect_comm]
    arg 2; ext id
    rw [← univ_product_univ,expect_product]
  apply expect_congr rfl
  intro id _
  exact (tapeLaw parent (word a r) full (equation L I (msg a r)) (publicInput a) id h
    (fun l z => (observe a id (some z)).expect l fun _ yes => if yes then 1 else 0)
    (fun m α => claim a (r,m,α))
    (fun m α stamp p => compiled_eq L I _ m α _ stamp (pin (word a r) p))).symm

section
open Privacy.Bridge
variable {C : R1CS.ChipCircuit} (p : Placement.Checked) (x : Security.Public)
  (inner : InnerTape) (u a d : F) (kernel : Certified C) (w : R1CS.Witness C.numWords)
  (sat : p.Satisfies C.toInstance kernel.certificate.publicSize x w)

def reply (I : Circuit) (y : Seeds) := (response (inner.plan I) u y,a,d)

include sat in
/-- A satisfying circuit witness solves the public equation for every mask.
This fact is independent of the basis and any position tests. -/
theorem solves (r : Seeds) (m : Masks) :
    let I := binary kernel.dimensions x
    let y := Privacy.Bridge.send (inner.clear I (p.rsBits w)) (inner.plan I) u r
    (publicClaim p.layout I (reply inner u a d I y)).claim.holds (p.rsWord w r + scatter m) := by
  let e : PublicTape := ⟨inner,u,a,d,fun _ => none⟩
  intro I y
  apply (Equation.claim_iff (publicClaim p.layout I (reply inner u a d I y)) (p.rsWord w r + scatter m)).mpr
  have h := e.correct p.layout I (p.rsBits w) (fun b => p.rsWord w b + scatter m)
      (p.rsStatement kernel x w sat)
      (p.rsMasked (p.rsPlaced kernel x w sat inner) (fun _ => m)) r
  simpa only [Outer.Equation.holds,publicClaim,reply,PublicTape.claim,e,y] using h

end

end Review.Fields
