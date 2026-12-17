import Review.Verifier
import Review.Proof.Inner
import Review.Proof.Sound

noncomputable section
namespace Review
open Ironwood Boundary RSM3 Composition
set_option maxRecDepth 6000
set_option maxHeartbeats 850000
set_option synthInstance.maxSize 5000

/-- Evaluating an affine expression on unit vectors gives exactly the
coefficients accumulated by the compositional implementation. -/
theorem coefficients {e : Word → F} (f : Form e) : affine e = f.claim := by
  have zero : e 0 = f.offset := by rw [f.correct]; simp
  have same : (affine e).linear = f.coeff := by
    funext i j
    simp only [affine,zero]
    rw [f.correct]
    simp [ite_and,mul_ite]
  exact congrArg₂ (fun v x => DriftLab.Binary.Sum.mk 0 v x) same zero

variable {C : R1CS.ChipCircuit} (d : Dimensions C)

def key : Key :=
  matrices (binary d (Vector.replicate 200 0))

open Inner Online DriftLab

private theorem map_scope {A B C : Type} (c : Context) (p : Check (Reply c) A)
    (f : A → B) (k : B → Check Online.Oracle C) :
    (atKey c (p >>= fun a => pure (f a)) >>= k) =
      (atKey c p >>= fun a => k (f a)) := by
  cases p with
  | mk p =>
    change Check.bind _ _ = Check.bind _ _
    simp only [Check.bind,atKey]
    congr 1
    induction p with
    | done x => cases x <;> rfl
    | query i next ih =>
      simp only [Algo.bind,scope]
      exact congrArg (Algo.query _) (funext ih)

theorem equation_eq (L : Layout) (x : Security.Public) (b : Batch) (a : F) (t : Word) :
    equation L x (computed b.response.plan) b a t = (L.opening (binary d x) t).final b a := by
  have restored : words L x t = L.words (binary d x) t := by
    funext i
    simp only [words,publicBits_eq]
    rfl
  simp only [Opening.final,Opening.mixed,Linear.deviations,Opening.lhs,Opening.target,
    Opening.root,Layout.opening,equation,computed,unmask_score,restored]
  ring

theorem check_eq (layout : Layout) (x : Security.Public) (p : Reference.Proof) :
    check (key d) layout x p = Reference.verify d layout x p := by
  have eq (z : Plan) (b : {b : Batch // b.response.plan = (computed z).plan}) (a : F) :
      affine (equation layout x (computed z) b.val a) = layout.claim (binary d x) b.val a := by
    obtain ⟨b,hb⟩ := b
    change b.response.plan = z at hb
    subst z
    rw [show equation layout x (computed b.response.plan) b a = _ from
      funext (equation_eq d layout x b a)]
    exact coefficients (layout.compile (binary d x) b a)
  have instance_eq : key d = matrices (binary d x) := rfl
  simp only [check,instance_eq,inner_eq,map_scope,eq]
  rfl

theorem sound (kernel : Certified C) : Secure (key kernel.dimensions) := by
  intro layout
  unfold verify
  simp only [check_eq]
  exact reference kernel layout

def certify (kernel : Certified C) : {k : Key // Secure k} :=
  ⟨key kernel.dimensions,sound kernel⟩

run_cmd auditAxioms [``check_eq,``certify]
end Review
