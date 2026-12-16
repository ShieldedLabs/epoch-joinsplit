import Proofs.Hash.Poseidon.Round.Trace

/-! The state used by each round is read from the packed permutation caller
or from the fixed capacity word. A round's evidence consists of the concrete
program, connected child certificates and return pins of that invocation. -/
namespace Ironwood.R1CS.Circuit.JoinSplit.PoseidonProof
open Matrix RecoveryBlake2 PackedAdder
local instance : NeZero RecoveryJoinSplit.baseModulus := ⟨by decide⟩

inductive FrameEvidence (C : ChipCircuit) (s : Schedule) (a : RoundSite) (ix : PortIndex) : Prop
  | full (tuned : Bool) (fullRound : isFull a.index=true) (use : Nat → ChildUse)
    (program : (full (s.round a.index).mix tuned).check {a.definition with body := a.group.body})
    (calls : PlacedCalls C ix a.group a.instanceIndex use (full (s.round a.index).mix tuned).ops (Cursor.begin 6))
    (returns : a.returns (full (s.round a.index).mix tuned).resultPin)
  | sparse (partialRound : isFull a.index=false) (sparse : a.sparse=true) (use : Nat → ChildUse)
    (mix : sparseMix (s.round a.index).mix = (s.round a.index).mix)
    (program : (sparseRound ((s.round a.index).mix 0 0)).check {a.definition with body := a.group.body})
    (calls : PlacedCalls C ix a.group a.instanceIndex use (sparseRound ((s.round a.index).mix 0 0)).ops (Cursor.begin 10))
    (returns : a.returns (sparseRound ((s.round a.index).mix 0 0)).resultPin)
  | fused (partialRound : isFull a.index=false) (f : Fused)
    (mix : f.m = (s.round a.index).mix) (program : f.check a.group.body) (returns : a.returns fusedOutput)

theorem physicalRound {C : ChipCircuit} {pub : Witness C.publicWords} {W : Witness C.numWords}
    (sat : C.Satisfies pub W) (placed : checkFramePlacement C.numPackets 0 C.groups.toList)
    {s : Schedule} {a : RoundSite} {rx ix : PortIndex} (ports : a.check s C rx)
    (member : a.group ∈ C.groups.toList) (active : a.instanceIndex < a.group.invocations)
    (frame : FrameEvidence C s a ix) {v : V} (input : atInput a W v) (j : Fin 3) :
    natAt (a.caller.pinVal W a.side) (a.resultPin+255*j.val) =
      (((s.round a.index).mix *ᵥ sbox (isFull a.index) (v+(s.round a.index).add)) j).val := by
  cases frame with
  | full tuned idx use program calls ret =>
    rw [idx]
    exact ordinaryFull sat placed member active ports tuned program calls ret input j
  | sparse idx sparse use mix program calls ret =>
    rw [idx]
    exact ordinarySparse sat placed member active ports sparse mix program calls ret input j
  | fused idx f mix program ret =>
    rw [idx,returnedWord sat ports ret,←mix]
    apply fusedFrame_sound program (C.frameHolds_of_checkedPlacement placed sat member active) sat.1.2.2.1 v _ input
    intro i
    have h := roundWord sat ports i.val (by have := i.isLt;omega)
    simpa only [natAt,Canonical.value,RoundSite.coeff,i.isLt,↓reduceIte,Fin.ofNat_eq_cast,Fin.cast_val_eq_self] using h

def inFrame (g : ChipGroup) (inv : Nat) (source : Source) (i : Nat) : Refs := match source with
  | .pin p => wire g inv (p+i)
  | .literal x => constant (x.val.testBit i)

def RoundSite.reads (a : RoundSite) (g : ChipGroup) (inv : Nat) (sources : Fin 3 → Source) :=
  (List.finRange 3).all fun j => (List.range 255).all fun i =>
    a.state (255*j.val+i) == inFrame g inv (sources j) i

theorem stateWords {C : ChipCircuit} {pub : Witness C.publicWords} {W : Witness C.numWords}
    (sat : C.Satisfies pub W) {s : Schedule} {a : RoundSite} {rx : PortIndex} (ports : a.check s C rx)
    {g : ChipGroup} {inv : Nat} {sources : Fin 3 → Source} (ok : a.reads g inv sources)
    {v : V} (values : ∀ j, (sources j).read (g.pinVal W inv) = (v j).val) : atInput a W v := by
  intro j
  apply Nat.eq_of_testBit_eq
  intro i
  rw [natAt,Canonical.value,BitVec.testBit_toNat]
  by_cases hi : i<255
  · rw [decode_bit _ _ hi]
    have b := roundStateBit sat ports ⟨255*j.val+i,by have := j.isLt;omega⟩
    rw [beq_iff_eq.mp (List.all_eq_true.mp (List.all_eq_true.mp ok j (List.mem_finRange _)) i (List.mem_range.mpr hi))] at b
    rw [←values j]
    cases heq : sources j with
    | literal x =>
      rw [heq] at b
      simpa only [inFrame,Source.read,evalConst sat,operandPin,consecutive,parity,Bool.xor_false,Nat.add_assoc] using b
    | pin p =>
      rw [heq] at b
      simp only [Source.read,natAt,Canonical.value,BitVec.testBit_toNat,decode_bit _ _ hi,consecutive,parity,Bool.xor_false]
      simpa only [operandPin,Nat.add_assoc,inFrame,wire,eval,ChipGroup.pinVal,Bool.xor_false] using b
  · rw [BitVec.getLsbD_of_ge _ _ (by omega),Nat.testBit_lt_two_pow
      ((ZMod.val_lt (v j)).trans_le ((show RecoveryJoinSplit.baseModulus ≤ 2^255 by decide).trans (Nat.pow_le_pow_right (by decide) (by omega))))]

def initialSources : Fin 3 → Source := ![.pin 1,.pin 256,.literal (RecoveryJoinSplit.baseFromNat (2^65))]
def previousSources (prior : RoundSite) (j : Fin 3) : Source := .pin (prior.resultPin+255*j.val)

theorem initialInput {C : ChipCircuit} {pub : Witness C.publicWords} {W : Witness C.numWords}
    (sat : C.Satisfies pub W) {s : Schedule} {a : RoundSite} {rx : PortIndex} (ports : a.check s C rx)
    (link : a.reads a.caller a.side initialSources) (x y : F)
    (hx : natAt (a.caller.pinVal W a.side) 1 = x.val) (hy : natAt (a.caller.pinVal W a.side) 256 = y.val) :
    atInput a W (initial x y) := by
  apply stateWords sat ports link
  intro j
  fin_cases j
  · exact hx
  · exact hy
  · rfl

end Ironwood.R1CS.Circuit.JoinSplit.PoseidonProof
