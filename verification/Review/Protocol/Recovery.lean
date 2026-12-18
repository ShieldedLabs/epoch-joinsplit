import Review.Protocol.Acceptance
import Review.Challenges.JointComplete

/-! Specialize typed outer acceptance to the Recovery equation. The
inner tape and bridge scalars remain caller inputs. The mask multiplier
is sampled independently and its zero case is counted as refusal. -/
noncomputable section
namespace Review.Protocol.Honest
open Drift Ironwood Boundary Outer Online Composition Fields
open Privacy.RS.Concrete Privacy.Bridge Finset
open OuterProof (full)
open scoped Classical BigOperators
set_option synthInstance.maxSize 5000
set_option maxRecDepth 6500
set_option maxHeartbeats 1000000

variable {C : R1CS.ChipCircuit} (dims : Dimensions C) (p : Placement.Checked)
    (x : Security.Public) (w : R1CS.Witness C.numWords) (r : Seeds) (m : Privacy.RS.Masks)
    (draw : Stamp → EntryPin → Challenges) (h : Online.Log)

/-- The typed experiment includes both refusing and failing to verify. -/
def failure :=
  let word := p.rsWord w r + scatter m
  𝔼 α : F, if α = 0 then 1 else
    let claim := honestClaim dims p x w r m (fun a y => {draw a y with alpha := α})
    𝔼 d, (prove full word claim x d >>= fun z => verifier basis z.1 z.2).run.expect h
      (fun _ out => if out.isSome then 0 else 1)

theorem recovery (kernel : Certified C) (covers : Placement.covers p.data C)
    (sat : C.Satisfies (R1CS.Circuit.JoinSplit.Public.packFor kernel.certificate.publicSize x) w) :
    failure kernel.dimensions p x w r m draw h ≤ 657 / 2^128 + (h.length : ℝ) / 2^256 := by
  let b : ℝ := 656 / 2^128 + (h.length : ℝ) / 2^256
  unfold failure
  refine le_trans (guardedMean (Fields.Tests.Bound.avoid 0) _ (fun _ => b)
    (by intro; unfold b; positivity) ?_ ?_) ?_
  · intro α
    split
    · exact le_rfl
    apply expect_le univ_nonempty
    intro d _
    exact (OuterProof.boundedDraws _ h _ (by intro l y; split <;> simp)).1.2
  · intro α nz
    rw [ite_eq_right nz]
    apply completeness
    intro stamp points
    dsimp only [honestClaim]
    rw [compiled_eq]
    exact ⟨mixedValid _ _ _ _ (solves p x _ _ _ _ kernel w
      (p.of_cover kernel x w covers sat) r m),rfl⟩
  · rw [Fintype.expect_const]
    unfold b Sender.unitLoss
    norm_num
    linarith

end Review.Protocol.Honest
