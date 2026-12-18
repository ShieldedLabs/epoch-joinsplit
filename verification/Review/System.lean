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

structure System (C : R1CS.ChipCircuit) where
  send : Placement.Checked → Security.Public → R1CS.Witness C.numWords →
    Privacy.Bridge.Seeds → Privacy.RS.Masks → Digest → Algo Online.Oracle (Option Reference.Proof)
  verify : Composition.Layout → Verifier Reference.Proof

variable {C : R1CS.ChipCircuit} (sys : System C) (width : C.publicWords = 26)

def ValidInput (p : Placement.Checked) (x : Security.Public) (w : R1CS.Witness C.numWords) :=
  Placement.covers p.data C ∧ C.Satisfies (R1CS.Circuit.JoinSplit.Public.packFor width x) w

def System.failure (p : Placement.Checked) (x : Security.Public) (w : R1CS.Witness C.numWords) :=
  𝔼 r, 𝔼 m, 𝔼 d, (sys.send p x w r m d).expect [] fun l out =>
    match out with
    | none => 1
    | some proof => (sys.verify p.layout x proof).expect l fun _ z => if z.isSome then 0 else 1

def System.real (p : Placement.Checked) (x : Security.Public) (w : R1CS.Witness C.numWords)
    (h : Online.Log) (after : Follow) :=
  𝔼 r, 𝔼 m, 𝔼 d, (sys.send p x w r m d).expect h fun l out => yes l (after d out)

def System.Secure : Prop :=
  (∀ layout, Knowledge (sys.verify layout)) ∧
  (∀ p x w, ValidInput width p x w → sys.failure p x w ≤ 9216 / 100000) ∧
  ∃ sim : Placement.Checked → Security.Public → (h : Online.Log) → Digest → Rank.Sampler h,
    ∀ {A : Type} (start : Algo Online.Oracle A) (place : A → Placement.Checked)
      (input : A → Security.Public) (wit : A → R1CS.Witness C.numWords) (observe : A → Follow),
      (∀ a, ValidInput width (place a) (input a) (wit a)) →
      ∀ q, Reference.maxCalls start + q ≤ 2^63 →
      (∀ a d out, Reference.maxCalls (observe a d out) ≤ q) →
      |start.expect [] (fun h a => sys.real (place a) (input a) (wit a) h (observe a)) -
       start.expect [] (fun h a => 𝔼 d, (sim (place a) (input a) h d).run d (observe a))| ≤
        3561 / 2^128

set_option maxHeartbeats 400000
attribute [local irreducible] Finset.expect Review.prove Review.check
variable {C : R1CS.ChipCircuit} (dims : Dimensions C)

def recovery : System C where
  send p x w r m d := (prove dims p x w r m d).run.bind fun out => .done (Rank.release out)
  verify := verify (key dims)

variable (p : Placement.Checked) (x : Security.Public) (w : R1CS.Witness C.numWords)

theorem recovery_failure :
    (recovery dims).failure p x w = Rank.failure x p dims w := by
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
    (recovery dims).real p x w h after = Rank.executed x p (Rank.guarded after) dims w h := by
  simp only [System.real,recovery,Algo.expect_bind,Rank.executed,Rank.guarded]
  rfl

theorem recovery_secure (cert : Certified C) :
    (recovery cert.dimensions).Secure cert.certificate.publicSize := by
  let parent : Privacy.Trees.Parent := fun a _ => a
  refine ⟨sound cert,?_,fun p x h d => Rank.sampler x p cert.dimensions h parent d,?_⟩
  · intro p x w ok
    rw [recovery_failure]
    exact Rank.acceptance x p w cert ok.1 ok.2
  intro A start place input wit observe valid q budget cap
  simp only [recovery_real,← Rank.simulate_eq]
  exact Rank.adaptiveInputs parent cert start place input wit observe (fun a => (valid a).1)
    (fun a => (valid a).2) q budget cap

def loadSystem : IO (Σ i : Instance, {sys : System i.circuit // sys.Secure i.width}) := do
  let ⟨_, cert⟩ ← checkedDimensions
  return ⟨⟨_,cert.dimensions,cert.certificate.publicSize⟩,recovery cert.dimensions,recovery_secure cert⟩

end Review
