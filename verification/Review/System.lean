import Review.Load

/-! The certificate returns a pair of algorithms. All three guarantees
refer to this pair. The simulator has no access to the witness, observer
state or continuation when it draws a proof and an oracle table. -/
noncomputable section
namespace Review
open DriftLab Ironwood Boundary Finset Prefix
open FiatShamir.Blake3 (Digest)
open scoped Privacy.Bridge Classical BigOperators
set_option synthInstance.maxSize 5000
set_option maxRecDepth 6500

structure System where
  equations : R1CS.Instance
  width : equations.publicWords = 26
  send : Placement.Checked → Security.Public → R1CS.Witness equations.numWords →
    Privacy.Bridge.Seeds → Privacy.RS.Masks → Digest → Algo Online.Oracle (Option Reference.Proof)
  verify : Composition.Layout → Verifier Reference.Proof

variable (sys : System)

def System.failure (p : Placement.Checked) (x : Security.Public) (w : R1CS.Witness sys.equations.numWords) :=
  𝔼 r, 𝔼 m, 𝔼 d, (sys.send p x w r m d).expect [] fun l out =>
    match out with
    | none => 1
    | some proof => (sys.verify p.layout x proof).expect l fun _ z => if z.isSome then 0 else 1

def System.real (p : Placement.Checked) (x : Security.Public) (w : R1CS.Witness sys.equations.numWords)
    (h : Online.Log) (after : Follow) :=
  𝔼 r, 𝔼 m, 𝔼 d, (sys.send p x w r m d).expect h fun l out => yes l (after d out)

def System.Secure : Prop :=
  (∀ layout, Knowledge (sys.verify layout)) ∧
  (∀ (p : Placement.Checked) x w, p.Satisfies sys.equations sys.width x w → sys.failure p x w ≤ 9216 / 100000) ∧
  ∃ sim : Placement.Checked → Security.Public → (h : Online.Log) → Digest → Rank.Sampler h,
    ∀ {A : Type} (start : Algo Online.Oracle A) (place : A → Placement.Checked)
      (input : A → Security.Public) (wit : A → R1CS.Witness sys.equations.numWords) (observe : A → Follow),
      (∀ a, (place a).Satisfies sys.equations sys.width (input a) (wit a)) →
      ∀ q, Reference.maxCalls start + q ≤ 2^63 →
      (∀ a d out, Reference.maxCalls (observe a d out) ≤ q) →
      |start.expect [] (fun h a => sys.real (place a) (input a) (wit a) h (observe a)) -
       start.expect [] (fun h a => 𝔼 d, (sim (place a) (input a) h d).run d (observe a))| ≤
        3561 / 2^128

set_option maxHeartbeats 400000
attribute [local irreducible] Finset.expect Review.prove Review.check
variable {C : R1CS.ChipCircuit} (dims : Dimensions C)

def recovery (width : C.publicWords = 26) : System where
  equations := C.toInstance
  width := width
  send p x w r m d := (prove dims p x w r m d).run.bind fun out => .done (Rank.release out)
  verify := verify (key dims)

variable (width : C.publicWords = 26) (p : Placement.Checked) (x : Security.Public)
  (w : R1CS.Witness (recovery dims width).equations.numWords)

theorem recovery_failure :
    (recovery dims width).failure p x w = Rank.failure x p dims w := by
  simp only [System.failure,recovery,Rank.failure,Bind.bind,Check.bind,Check.need,Algo.expect_bind]
  iterate 3 apply expect_congr rfl; intro _ _
  apply congrArg
  funext l out
  cases out with
  | none => rfl
  | some proof =>
    simp only [Algo.expect,Algo.bind]
    cases Rank.release (some proof) <;> rfl

theorem recovery_real (h : Online.Log) (after : Follow) :
    (recovery dims width).real p x w h after = Rank.executed x p (Rank.guarded after) dims w h := by
  simp only [System.real,recovery,Algo.expect_bind,Rank.executed,Rank.guarded]
  rfl

theorem recovery_secure (cert : Certified C) :
    (recovery cert.dimensions cert.certificate.publicSize).Secure := by
  let parent : Privacy.Trees.Parent := fun a _ => a
  refine ⟨sound cert,?_,fun p x h d => Rank.sampler x p cert.dimensions h parent d,?_⟩
  · intro p x w ok
    rw [recovery_failure]
    exact Rank.acceptance x p w cert ok
  intro A start place input wit observe valid q budget cap
  simp only [recovery_real,← Rank.simulate_eq]
  exact Rank.adaptiveInputs parent cert start place input wit observe valid q budget cap

def loadSystem : IO {sys : System // sys.Secure} := do
  let ⟨_, cert⟩ ← checkedDimensions
  return ⟨recovery cert.dimensions cert.certificate.publicSize,recovery_secure cert⟩

end Review
