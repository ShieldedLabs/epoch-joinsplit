import Proofs.Recovery.Opening

/-! Collect the local gate proofs on the final assignment, in the same
order as the invocation schedule checked against the compiled circuit. -/
namespace Ironwood.Recovery
open R1CS R1CS.Circuit R1CS.Circuit.JoinSplit RecoveryJoinSplit
open PoseidonProof TransferInputs CompiledWitness FixedLookup PointFrame VariableBase
attribute [local irreducible] Orchard.parameters
set_option maxRecDepth 8192
variable {C : ChipCircuit} {W : Witness C.numWords}

private theorem nullifierGates {g ports t} {n : Nullifiers C g ports}
    (h : n.Installed t W) : Invocation.Gates W n.locations :=
  ((Invocation.gates_map fun j => ⟨(n.rounds.frame j).member,h.rounds.gateValues j⟩).append
    (Invocation.gates_map fun j => ⟨n.parents.member.member,h.parents.gates j⟩)).append
    (Invocation.gates_map fun j => ⟨(n.arithmetic.job j).writer.member.member,h.arithmetic.gates j⟩)

private theorem fixedGates {ports} {b : FixedBases C ports}
    (h : b.Installed W) : Invocation.Gates W b.writes :=
  ((Invocation.gates_map fun i => ⟨(b.scalars.use i).frame.member.member,(h.scalars i).gates⟩).append
    (Invocation.gates_map fun j => ⟨(b.children (cached j)).member.member,(h.windows j).1⟩)).append
    (Invocation.gates_map fun v => ⟨(b.fields (isSquare v.val.2)).member.member,(h.products v).gates⟩)

private theorem packed {b : ChipBody} {w v : Nat → Bool} (bounds : b.checkPinBounds)
    (same : ∀ p≤64*b.usedWords, w p=v p) (h : b.LocalHolds v) : b.LocalHolds w := by
  intro e
  have eqn := localEq bounds same
  rw [eqn .a e,eqn .b e,eqn .c e]
  exact h e

private theorem variableGates {a : GLV.Batch C} {b : GLV.Chain a} {s t}
    {valid : transferRules Orchard.parameters s t} (h : b.Placed valid W) :
    Invocation.Gates W b.locations := by
  repeat' apply Invocation.Gates.append
  · apply Invocation.gates_map
    rintro ⟨i,r⟩
    refine ⟨(a.member r).member,?_⟩
    cases r with
    | caller => exact h.1.digits.variableGates i
    | split => exact h.1.digits.splitGates i
    | digit j => exact h.1.digits.gates i j
  · obtain ⟨_,_,_,adds⟩ := h.1
    exact Invocation.gates_map fun j => ⟨(b.sums.net.groups.atRole j.2).member,adds.gates j⟩
  · apply Invocation.gates_map
    rintro ⟨j,_|r⟩
    · obtain ⟨_,_,step,_,read⟩ := h.2.1.parents j
      exact ⟨a.ops.doubleAdd.group.member,packed b.loops.boundPins read step.sat⟩
    · exact ⟨b.loops.field.member.member,(h.2.1.fields j r).gates⟩
  · apply Invocation.gates_map
    intro v
    let f := b.fields.fields (GLV.Products.schedule v.2).sq
    obtain ⟨_,_,_,_,_,link,_,read⟩ := h.2.2 v
    exact ⟨f.member.member,packed (b.fields.site v).pins read (f.body.symm ▸ link.holds)⟩

open PositionalPorts.CachedDouble

theorem ChildPlan.Installed.gates {m : Members C} {note cm ports} {b : ChildPlan m note cm ports}
    {hashes : Batch C} {s t} {valid : transferRules Orchard.parameters s t}
    (h : b.Installed valid W) (hash : ∀ u, let a := hashes.loc u
        a.group.body.LocalHolds (a.group.pinVal W a.index)) :
    Invocation.Gates W (b.writes hashes) := by
  refine Invocation.Gates.append (Invocation.gates_map ?_) ?_
  · exact fun j => ⟨(b.fixed.fields (PrivateChildren.square j.2.2)).member.member,(h.points j).gates⟩
  refine Invocation.Gates.append (Invocation.gates_map ?_) ?_
  · exact fun j => ⟨(b.fixed.fields true).member.member,(h.squares j).gates⟩
  refine Invocation.Gates.append (Invocation.gates_map ?_) ?_
  · exact fun j => ⟨(b.chain.sums.net.groups.atRole j.2).member,h.additions.gates j⟩
  refine Invocation.Gates.append (Invocation.gates_map ?_) ?_
  · exact fun j => ⟨(owner hashes.family (PositionalPorts.TransferHash.Shape j.1) j.2).member,hash j⟩
  exact (variableGates h.variableBase).append ((fixedGates h.fixed).append (nullifierGates h.permutations))

end Ironwood.Recovery
