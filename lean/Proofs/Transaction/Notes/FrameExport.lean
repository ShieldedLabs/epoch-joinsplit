import Proofs.Transaction.Notes.Placement
import Proofs.Transaction.Notes.PrfInputs

namespace Ironwood.R1CS.Circuit.JoinSplit.NoteParent
open RecoveryJoinSplit PoseidonProof TransferPrf

def check {C : ChipCircuit} {groups : RootGroups} {hash pathPorts constants}
    (path : Path.CertifiedPaths C groups hash pathPorts constants) (prf : Groups C) (g : ChipGroup) (d : ChipDef)
    (cm : Nat) (ix : RecoveryBlake2.PortIndex)
    (base : ∀ {s t}, transferRules Orchard.parameters s t → ∃ W : Witness C.numWords, Joint prf path s t W ∧
      Placed g d cm s t W ∧ Digests prf g cm ix W) :
    Option (PLift (∀ {s t}, transferRules Orchard.parameters s t → ∃ W : Witness C.numWords, Joint prf path s t W ∧
      Placed g d cm s t W ∧ Digests prf g cm ix W ∧ AllInputs prf g cm ix W)) :=
  if h : (List.finRange 4).all (fun j => [false,true].all (fun b => (sites prf g cm j b).1.checkCalls C ix)) then
    some ⟨by
      intro s t opening
      obtain ⟨W,joint,parents,returns⟩ := base opening
      refine ⟨W,joint,parents,returns,inputCopies joint.expansions parents.args joint.publicBytes.2.2.1 ix ?_⟩
      intro j b
      exact List.all_eq_true.mp (List.all_eq_true.mp h j (List.mem_finRange j)) b (by cases b <;> decide)⟩
  else none

end Ironwood.R1CS.Circuit.JoinSplit.NoteParent
