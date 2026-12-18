import Proofs.Transaction.Assembly.Root
import Proofs.Hash.Poseidon.Arithmetic.Opening

/-! The public prefix, transaction frames and their callees must be
constructed on one assignment. These addresses refer to the same
compiled circuit as the transfer reader. -/
namespace Ironwood.Recovery
open R1CS R1CS.Circuit R1CS.Circuit.JoinSplit RecoveryJoinSplit
open PoseidonProof TransferInputs

/-- The two nullifier permutations share the checked round schedule, the
transaction's input frames and a single index of physical copy lanes. -/
structure Nullifiers (C : ChipCircuit) (g : RootGroups) (ports : RecoveryBlake2.PortIndex) where
  schedule : Schedule
  model : schedule.check Orchard.parameters
  rounds : RoundBatch C schedule
  parents : PermutationBatch rounds
  links : RoundConnections parents ports
  boundary : boundaryChecks parents g ports
  arithmetic : ArithmeticBatch parents ports
  calls : Array ChildUse
  coverage : arithmetic.covers calls

structure Nullifiers.Installed {C g ports} (n : Nullifiers C g ports) (t : Transfer)
    (W : Witness C.numWords) : Prop where
  rounds : n.rounds.Installed (nullifierInputs t) W
  parents : n.parents.Installed (nullifierInputs t) W
  arithmetic : n.arithmetic.Installed (nullifierInputs t) W
  arguments : n.links.ArgCopies W
  results : n.parents.ReturnCopies ports W
  inputs : NullifierCopies n.parents g ports W

structure OpeningPlan (C : ChipCircuit) (g : RootGroups) where
  hash : ChipGroup
  ports : RecoveryBlake2.PortIndex
  constants : ConstantPorts
  paths : Path.CertifiedPaths C g hash ports constants
  prf : TransferPrf.Groups C
  note : GroupMember C
  noteDef : ChipDef
  keyDef : ChipDef
  cm : Nat
  nullifiers : Nullifiers C g ports

variable {C : ChipCircuit} {g : RootGroups}

def keyLayout (g : RootGroups) : KeyParent.Layout := ⟨g.pins.externalIvk,g.pins.internalIvk⟩

def OpeningPlan.Installed (p : OpeningPlan C g) (slots : Copies) (s : Statement) (t : Transfer)
    (W : Witness C.numWords) :=
  OpeningWitness p.paths p.prf p.note.group p.noteDef p.keyDef p.cm (keyLayout g)
    p.ports slots p.ports s t W

structure OpeningConstruction (C : ChipCircuit) (g : RootGroups) (slots : Copies) where
  plan : OpeningPlan C g
  extra : Tuned.extra C g plan.keyDef slots 1024
  build : ∀ {s t}, transferRules Orchard.parameters s t →
    ∃ W, plan.Installed slots s t W ∧ plan.nullifiers.Installed t W

end Ironwood.Recovery
