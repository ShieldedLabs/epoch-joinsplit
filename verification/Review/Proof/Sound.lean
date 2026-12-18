import Review.Proof.Extract
import Checks

noncomputable section
namespace Review
open Ironwood Security Boundary Boundary.Reference Online
open scoped Classical
set_option maxRecDepth 6000
set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 5000

theorem unpack_decoded {n} (g : R1CS.Circuit.JoinSplit.RootGroups) (x : Public)
    (w : R1CS.Witness n) (t : RecoveryJoinSplit.Transfer)
    (h : (R1CS.Circuit.JoinSplit.TransferProof.decode g x w).map Prod.snd = some t) :
    Payload.unpack (Output.read g w) = t := by
  rw [Output.decode]
  unfold R1CS.Circuit.JoinSplit.TransferProof.decode at h
  cases RecoveryJoinSplit.Statement.decode x <;> simp_all

theorem reference {C : R1CS.ChipCircuit} (kernel : Certified C) (layout : Composition.Layout) :
    Knowledge Online.raw (fun x p => (Reference.verify kernel.dimensions layout x p).run) := by
  let groups := kernel.certificate.root.groups
  refine ⟨_,Extract.cost groups layout.privateAt,?_⟩
  intro adversary run failure
  refine le_trans (run.prob_le_of_replay ?_) (knowledge_soundness kernel layout adversary)
  rintro l ⟨x,_|z⟩ _ miss
  · exact False.elim miss
  · change ¬Opens x (Payload.unpack (Extract.compute groups layout.privateAt ⟨x,z,raw l⟩)) at miss
    dsimp only
    cases e : Reference.extract groups layout.privateAt x z (raw l) with
    | none => trivial
    | some t =>
      have h := unpack_decoded groups x (readPacked (Extract.packed layout.privateAt ⟨x,z,raw l⟩)) t e
      unfold Extract.compute at miss
      rw [h] at miss
      exact miss

run_cmd auditAxioms [``reference]
end Review
