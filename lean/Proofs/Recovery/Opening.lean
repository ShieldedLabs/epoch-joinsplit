import Proofs.Compiler.Placement.Coverage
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
  children : ChildPlan members note cm ports

variable {C : ChipCircuit} {g : RootGroups}

def OpeningPlan.Installed (p : OpeningPlan C g) (slots : Copies) (s : Statement) (t : Transfer)
    (W : Witness C.numWords) :=
  OpeningWitness p.paths p.prf p.note.group p.noteDef p.keyDef p.cm (keyLayout g)
    p.ports slots p.ports s t W

def OpeningPlan.fixedCaller (p : OpeningPlan C g) :=
  FixedLookup.Caller.site g p.note.group p.cm

def OpeningPlan.FixedReturns (p : OpeningPlan C g) (W : Witness C.numWords) :=
  ∀ i, (p.fixedCaller i).Returns (p.children.fixed.scalars.use i) W

open PositionalPorts.CachedDouble

namespace OpeningPlan
open TransferPrf

private def expansions := (List.finRange 4).map Use.key ++ (List.finRange 4).map Use.psi ++
  (List.finRange 4).map Use.randomness

/-- Transaction frames and their paths and personalized key expansions.
The second compression of each note randomness digest follows its first. -/
def parents (p : OpeningPlan C g) : List Invocation :=
  [⟨g.root,0⟩,⟨g.balance,0⟩,⟨g.keys,0⟩] ++
  (List.finRange 2).map (fun i => ⟨g.input,i.val⟩) ++
  (List.finRange 2).map (fun i => ⟨g.output,i.val⟩) ++
  (List.finRange 4).map (fun i => ⟨p.note.group,i.val⟩) ++
  (List.finRange 2).map (fun i => ⟨p.paths.placement.path,i.val⟩) ++
  ((List.finRange 2).product (List.finRange 33)).map
    (fun j => ⟨p.paths.placement.hash,Path.hashInvocation j.1.val j.2⟩) ++
  expansions.map (fun u => ⟨p.prf.hash.group,u.first+u.two.toNat⟩) ++
  (List.finRange 4).map (fun j => ⟨p.prf.hash.group,(Use.randomness j).first⟩) ++
  expansions.map (fun u => ⟨(p.prf.reducer u.isBase).group,u.reducerIndex⟩)

def schedule (p : OpeningPlan C g) (b : Batch C) := p.parents ++ p.children.writes b

theorem parentGates {p : OpeningPlan C g} {slots s t W}
    (h : p.Installed slots s t W) : Invocation.Gates W p.parents := by
  have joint := h.1.rest
  have paths := joint.membership
  have root : g.root ∈ C.groups.toList := p.root ▸ p.members.root
  have balance : g.balance ∈ C.groups.toList := p.root ▸ p.members.balance
  have key : g.keys ∈ C.groups.toList := p.root ▸ p.members.keyMember
  have inp : g.input ∈ C.groups.toList := p.root ▸ p.members.inputMember
  have out : g.output ∈ C.groups.toList := p.root ▸ p.members.outputMember
  unfold parents
  repeat' apply Invocation.Gates.append
  · intro a ha
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
    rcases ha with rfl|rfl|rfl
    · exact ⟨root,h.2.1.rootHolds⟩
    · exact ⟨balance,joint.balance⟩
    · exact ⟨key,h.1.keyFrame.holds⟩
  · exact Invocation.gates_map fun i => ⟨inp,(h.2.2.1.inputs i).1⟩
  · exact Invocation.gates_map fun i => ⟨out,(h.2.2.1.outputs i).1⟩
  · exact Invocation.gates_map fun i => ⟨p.note.member,h.1.notes.holds i⟩
  · exact Invocation.gates_map fun i => ⟨p.paths.placement.pathMember,paths.path i⟩
  · exact Invocation.gates_map fun j => ⟨p.paths.placement.hashMember,paths.children j.1 j.2⟩
  · apply Invocation.gates_map
    intro u
    have block := joint.expansions u
    refine ⟨p.prf.hash.member,?_⟩
    by_cases e : u.two
    · exact (block.lastBlock e).holds
    · exact (block.onlyBlock (Bool.eq_false_iff.mpr e)).holds
  · exact Invocation.gates_map fun j => ⟨p.prf.hash.member,((joint.expansions (.randomness j)).firstBlock rfl).holds⟩
  · exact Invocation.gates_map fun u => ⟨(p.prf.reducer u.isBase).member,(joint.expansions u).reducedBlock⟩

end OpeningPlan

structure OpeningConstruction (C : ChipCircuit) (g : RootGroups) (slots : Copies) (b : Batch C) where
  plan : OpeningPlan C g
  covered : Invocation.covers C (plan.schedule b)
  wiring : ∀ q, b.Checked g.keys plan.note.group q
  returns : ∀ i, (plan.fixedCaller i).Checked (plan.children.fixed.scalars.use i)
  blind : plan.children.blind.Checked g plan.note.group plan.cm
  extra : Tuned.extra C g plan.keyDef slots 1024
  start : ∀ {s t}, transferRules Orchard.parameters s t → ∃ W, plan.Installed slots s t W
  build : ∀ {s t old} (valid : transferRules Orchard.parameters s t), plan.Installed slots s t old →
    ∀ v : Values, (∀ q j, v q j 0=true) →
      ∃ W, plan.Installed slots s t W ∧ plan.children.Installed valid W ∧ b.Written v W

end Ironwood.Recovery
