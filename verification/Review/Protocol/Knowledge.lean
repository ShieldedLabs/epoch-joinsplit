import Review.Protocol.Decode
import Review.Outer.Knowledge

/-! Typed outer knowledge for any public basis rule fixed by the first
stamp. Even a malicious choice must give the extractor a word satisfying
the original claim and agreeing with the frozen first commitment. -/
noncomputable section
namespace Review.Protocol
open Ironwood Outer Outer.Family Online Boundary
open OuterProof (Statement Proof Encoding)
open scoped Classical
set_option synthInstance.maxSize 5000
set_option maxRecDepth 6500
set_option maxHeartbeats 1200000

variable (basis : Stamp → F)

def primary : Encoding First.schedule :=
  fun a t i => Boundary.encode (Shear.shear primaryTaps (basis a) t) i.val

def secondary : Encoding Second.schedule :=
  fun a t i => Boundary.encode (Shear.shear secondaryTaps (basis a) t) i.val

def verifier (x : Statement) (p : Proof) :=
  OuterProof.verifier x p (primary basis) (secondary basis)

structure Observation where
  scalar : F
  exits : Exits
  history : Commitment.History

def inputs : Bank Observation :=
  insert (wire Observation.scalar) (exitInputs Observation.exits)

theorem primary_eq (a : Stamp) :
    primary basis a = (setup (basis a)).first.encode := by
  funext t i
  simp only [primary,setup,Shear.encode_apply]
  exact encode_eq (s := First.schedule) (by decide) (by decide) _ i

theorem secondary_eq (a : Stamp) :
    secondary basis a = (setup (basis a)).second.encode := by
  funext t i
  simp only [secondary,setup,Shear.encode_apply]
  exact encode_eq (s := Second.schedule) (by decide) (by decide) _ i

theorem knowledge :
    ∃ extract : Observation → Composition.Word,
      Cost Observation.history inputs extract (2^54) ∧
      FailureBound (fun x p => (verifier basis x p).run) fun x z h =>
        OuterProof.valid x h (extract ⟨basis x.first,z,raw h⟩) (primary basis) := by
  have cost : Cost Observation.history inputs
      (Decoder.table Observation.history Observation.exits Observation.scalar) Decoder.price := by
    apply Decoder.cost <;> apply Cost.input <;>
      simp only [inputs,exitInputs,Set.mem_insert_iff,Set.mem_singleton_iff] <;> tauto
  refine ⟨_,cost.pad ((Nat.le_add_right _ _).trans Decoder.small),?_⟩
  refine OuterProof.recovers (codes := fun a => setup (basis a))
    (enc₁ := primary basis) (enc₂ := secondary basis) (fun a => valid (basis a))
    (primary_eq basis) (secondary_eq basis)

end Review.Protocol
