import Proofs.Hash.Poseidon.Trace

namespace Ironwood.R1CS.Circuit.JoinSplit.PoseidonProof
open Matrix RecoveryBlake2
local instance : NeZero RecoveryJoinSplit.baseModulus := ⟨by decide⟩

def changeOps (b : Basis) : List Op :=
  [.scale b.gamma 0,.scale b.a 1,.scale b.b 2,.add 4 5,.scale b.c 1,.scale b.d 2,.add 7 8]

def changeCursor (prior : RoundSite) (e child : Nat) : Cursor :=
  ⟨#[prior.resultPin,prior.resultPin+255,prior.resultPin+510],prior.resultPin+765,e,child⟩

def changeReg : Fin 3 → Nat := ![3,6,9]

def changes (b : Basis) (prior : RoundSite) (e child : Nat) (j : Fin 3) : Source :=
  .pin (((changeOps b).foldl Cursor.next (changeCursor prior e child)).regs[changeReg j]!)

theorem changeEval (b : Basis) (v : V) (j : Fin 3) :
    (run (changeOps b) #[v 0,v 1,v 2])[changeReg j]! = (b.matrix *ᵥ v) j := by
  fin_cases j <;> simp [run,changeOps,Op.eval,changeReg,Basis.matrix,Matrix.mulVec,dotProduct,Fin.sum_univ_three]

theorem changeIndex (b : Basis) (prior : RoundSite) (e child : Nat) (j : Fin 3) :
    changeReg j < ((changeOps b).foldl Cursor.next (changeCursor prior e child)).regs.size := by
  fin_cases j <;> simp [changeReg,changeOps,changeCursor,Cursor.next,Op.results]

def AtReturn (a : RoundSite) {n : Nat} (W : Witness n) (v : V) :=
  ∀ j : Fin 3, natAt (a.caller.pinVal W a.side) (a.resultPin+255*j.val) = (v j).val

def ChangeReady (C : ChipCircuit) (opIndex : PortIndex) (b : Basis) (prior next : RoundSite)
    (e child : Nat) (perm : ChipDef) (use : Nat → ChildUse) : Prop :=
  checkedOps {perm with body := prior.caller.body} (changeOps b) (changeCursor prior e child) ∧
  PlacedCalls C opIndex prior.caller prior.side use (changeOps b) (changeCursor prior e child) ∧
  next.reads prior.caller prior.side (changes b prior e child)

theorem changeInput {C : ChipCircuit} {pub : Witness C.publicWords} {W : Witness C.numWords}
    (sat : C.Satisfies pub W) (placed : checkFramePlacement C.numPackets 0 C.groups.toList)
    {s : Schedule} {prior next : RoundSite} {b : Basis} {e child : Nat} {perm : ChipDef} {ix rx : PortIndex}
    {use : Nat → ChildUse} (parent : prior.caller ∈ C.groups.toList) (active : prior.side < prior.caller.invocations)
    (ports : next.check s C rx) (ready : ChangeReady C ix b prior next e child perm use) {v : V} (old : AtReturn prior W v) :
    atInput next W (b.matrix *ᵥ v) := by
  have init : Matches (prior.caller.pinVal W prior.side) (changeCursor prior e child).regs #[v 0,v 1,v 2] := by
    have x := old 0
    have y := old 1
    have z := old 2
    change natAt _ (prior.resultPin+0) = _ at x
    simp only [Nat.add_zero] at x
    change natAt _ (prior.resultPin+255) = _ at y
    change natAt _ (prior.resultPin+510) = _ at z
    simp [Matches,changeCursor,x,y,z]
  obtain ⟨ops,calls,links⟩ := ready
  have endState := execOps (chip := {perm with body := prior.caller.body}) (C.frameHolds_of_checkedPlacement placed sat parent active) sat.1.2.2.1
    (changeOps b) _ _ ops init (checkedPrimitives sat placed _ _ calls)
  apply stateWords sat ports links
  intro j
  exact (endState.get (changeIndex b prior e child j)).trans (congrArg ZMod.val (changeEval b v j))

inductive StepEvidence (C : ChipCircuit) (s : Schedule) (prior next : RoundSite) (ix : PortIndex) : Prop
  | forward (identity : (s.round next.index).enter = 1)
    (links : next.reads prior.caller prior.side (previousSources prior))
  | change (b : Basis) (eqn : b.matrix = (s.round next.index).enter) (e child : Nat)
    (perm : ChipDef) (use : Nat → ChildUse) (parent : prior.caller ∈ C.groups.toList)
    (active : prior.side < prior.caller.invocations) (ready : ChangeReady C ix b prior next e child perm use)

theorem stepInput {C : ChipCircuit} {pub : Witness C.publicWords} {W : Witness C.numWords}
    (sat : C.Satisfies pub W) (placed : checkFramePlacement C.numPackets 0 C.groups.toList)
    {s : Schedule} {prior next : RoundSite} {ix rx : PortIndex} (ports : next.check s C rx)
    (step : StepEvidence C s prior next ix) {v : V} (old : AtReturn prior W v) :
    atInput next W ((s.round next.index).enter *ᵥ v) := by
  cases step with
  | forward identity links =>
    rw [identity,Matrix.one_mulVec]
    exact stateWords sat ports links old
  | change b eqn e child perm use mem active ready =>
    rw [←eqn]
    exact changeInput sat placed mem active ports ready old

end Ironwood.R1CS.Circuit.JoinSplit.PoseidonProof
