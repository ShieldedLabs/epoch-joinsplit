import Review.Protocol.Simulation.Sampler
import Review.Simulation.PriorCharge

/-! Compare released outcomes after arbitrary prior calls. Apply the
compression safety charge once, before the statement and witness are chosen. -/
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

open Commitment Prefix.Rank

variable {C : R1CS.ChipCircuit} (kernel : Certified C) {A : Type}
    (start : Algo Online.Oracle A) (placement : A → Placement.Checked)
    (input : A → Security.Public) (witness : A → R1CS.Witness C.numWords)
    (observe : A → Follow) (parent : Privacy.Trees.Parent)
    (valid : ∀ a, (placement a).Satisfies C.toInstance kernel.certificate.publicSize
      (input a) (witness a)) (q : ℕ) (budget : Reference.maxCalls start + q ≤ 2^63)
    (cap : ∀ a d out, Reference.maxCalls (observe a d out) ≤ q)

include valid budget cap in
theorem releasedBound :
    |realView kernel.dimensions start placement input witness observe -
      start.expect [] (fun h a => 𝔼 d, published (binary kernel.dimensions (input a))
        (input a) d h (observe a) parent (placement a))| ≤ 977 / 2^128 := by
  let I := fun a => binary kernel.dimensions (input a)
  let real := fun h a => 𝔼 d, exposed (I a) (input a) d h (observe a) parent (placement a) (witness a)
  let ideal := fun h a => 𝔼 d, published (I a) (input a) d h (observe a) parent (placement a)
  have law : prefixView kernel.dimensions start placement input witness observe =
      start.expect [] real := by
    apply congrArg (start.expect [])
    funext h a
    apply expect_congr rfl
    intro d _
    exact expose (I a) (input a) d h (observe a) parent (placement a) (witness a)
  have first := prefixBound kernel start placement input witness observe valid
  rw [law] at first
  have second : |start.expect [] real - start.expect [] ideal| ≤
      510 / 2^128 + Raw.fee (Reference.maxCalls start) := by
    refine Prefix.priorCharge start real ideal le_rfl (by positivity) ?_
      (fun h a => pathUnit _ _ _ _ _ _ _ (fun d p => cap a d (some p)))
    intro h clean len a safe
    have sub : (Online.raw h).length ≤ h.length := List.length_filterMap_le _ _
    have prior : Prefix.Cache h q := ⟨Outer.Family.clean h clean .raw,safe,
      (Nat.add_le_add_right (sub.trans len) q).trans budget⟩
    exact pathsBound _ _ _ _ _ (fun d p => cap a d (some p)) kernel (witness a) (valid a) prior
  refine (abs_sub_le _ _ _).trans ((add_le_add first second).trans ?_)
  have le : (Reference.maxCalls start : ℝ) ≤ 2^63 :=
    by exact_mod_cast (show Reference.maxCalls start ≤ 2^63 by omega)
  have fee : Raw.fee (Reference.maxCalls start) ≤ Raw.fee (2^63) := by
    unfold Raw.fee
    push_cast
    norm_num only [Nat.cast_ofNat] at le
    gcongr
  refine (add_le_add (add_le_add_right (div_le_div_of_nonneg_right le (by positivity)) _)
    (add_le_add_right fee _)).trans ?_
  norm_num [Raw.fee]

end Review.Protocol.Recovery
