import Proofs.Curve.FixedBase.Returns
import Proofs.Hash.Sinsemilla.Sequential.Wiring
import Proofs.Transaction.Assembly.Root
import Proofs.Recovery.Children

/-! The public prefix, transaction frames and their callees must be
constructed on one assignment. These addresses refer to the same
compiled circuit as the transfer reader. -/
namespace Ironwood.Recovery
open R1CS R1CS.Circuit R1CS.Circuit.JoinSplit RecoveryJoinSplit
open PoseidonProof TransferInputs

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
  members : Members C
  root : members.groups = g
  children : ChildPlan members ports

variable {C : ChipCircuit} {g : RootGroups}

def keyLayout (g : RootGroups) : KeyParent.Layout := ⟨g.pins.externalIvk,g.pins.internalIvk⟩

def OpeningPlan.Installed (p : OpeningPlan C g) (slots : Copies) (s : Statement) (t : Transfer)
    (W : Witness C.numWords) :=
  OpeningWitness p.paths p.prf p.note.group p.noteDef p.keyDef p.cm (keyLayout g)
    p.ports slots p.ports s t W

def OpeningPlan.fixedCaller (p : OpeningPlan C g) :=
  FixedLookup.Caller.site g p.note.group p.cm

def OpeningPlan.FixedReturns (p : OpeningPlan C g) (W : Witness C.numWords) :=
  ∀ i, (p.fixedCaller i).Returns (p.children.fixed.scalars.use i) W

open PositionalPorts.CachedDouble

structure OpeningConstruction (C : ChipCircuit) (g : RootGroups) (slots : Copies) (b : Batch C) where
  plan : OpeningPlan C g
  wiring : ∀ q, b.Checked g.keys plan.note.group q
  returns : ∀ i, (plan.fixedCaller i).Checked (plan.children.fixed.scalars.use i)
  blind : plan.children.blind.Checked g plan.note.group plan.cm
  extra : Tuned.extra C g plan.keyDef slots 1024
  start : ∀ {s t}, transferRules Orchard.parameters s t → ∃ W, plan.Installed slots s t W
  build : ∀ {s t old} (valid : transferRules Orchard.parameters s t), plan.Installed slots s t old →
    ∀ v : Values, (∀ q j, v q j 0=true) →
      ∃ W, plan.Installed slots s t W ∧ plan.children.Installed valid W ∧ b.Written v W

end Ironwood.Recovery
