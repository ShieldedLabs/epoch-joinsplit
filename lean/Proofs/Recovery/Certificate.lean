import Proofs.Recovery.CopySweep
import Proofs.Transaction.Root.HashDomains
import Proofs.Compiler.Wiring.PackedPorts

/-! Evidence established once for the compiled circuit, independently of
any public input or witness. See Check.lean for the executable entry point. -/
namespace Ironwood.Recovery
open R1CS R1CS.Circuit R1CS.Circuit.JoinSplit
open RecoveryJoinSplit
open PositionalPorts.CachedDouble PoseidonProof

structure OpeningConstruction (C : ChipCircuit) (g : RootGroups) (slots : Copies) (b : Batch C) where
  plan : OpeningPlan C g
  covered : Invocation.covers C (plan.schedule b)
  copies : Marks.complete C (plan.sweepCopies slots b).marks
  wiring : ∀ q, b.Checked g.keys plan.note.group q
  returns : ∀ i, (plan.fixedCaller i).Checked (plan.children.fixed.scalars.use i)
  blind : plan.children.blind.Checked g plan.note.group plan.cm
  extra : Tuned.extra C g plan.keyDef slots 1024
  start : ∀ {s t}, transferRules Orchard.parameters s t → ∃ W, plan.Installed slots s t W
  build : ∀ {s t old} (valid : transferRules Orchard.parameters s t), plan.Installed slots s t old →
    ∀ v : Values, (∀ q j, v q j 0=true) →
      ∃ W, plan.Installed slots s t W ∧ plan.children.Installed valid W ∧ b.Written v W

/-- Each field is indexed by the same compiled circuit. The root supplies
placement, wiring and component proofs. The opening construction shares the
root groups and copy addresses used in the soundness proof. -/
structure Certificate (C : ChipCircuit) where
  root : Tuned.Checked C
  ranges : PackedPorts.fits C
  hashes : PositionalPorts.CachedDouble.Batch C
  opening : Nonempty (OpeningConstruction C root.groups root.root.copies hashes)

theorem Certificate.publicSize {C} (cert : Certificate C) : C.publicWords = 26 :=
  cert.root.placement.size

end Ironwood.Recovery
