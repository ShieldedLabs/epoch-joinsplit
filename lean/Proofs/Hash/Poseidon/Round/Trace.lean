import Proofs.Hash.Poseidon.Invocations

namespace Ironwood.R1CS.Circuit.JoinSplit.PoseidonProof
open Matrix RecoveryBlake2 PackedAdder
local instance : NeZero RecoveryJoinSplit.baseModulus := ⟨by decide⟩

def RoundSite.returns (a : RoundSite) (result : Fin 3 → Nat) :=
  (List.finRange 3).all (fun j => (List.range 255).all (fun k =>
    a.out (255*j.val+k) == wire a.group a.instanceIndex (result j+k)))

theorem returnedWord {C : ChipCircuit} {pub : Witness C.publicWords} {W : Witness C.numWords}
    (sat : C.Satisfies pub W) {a : RoundSite} {ix : PortIndex} {s : Schedule} (wireOk : a.check s C ix)
    {pins : Fin 3 → Nat} (ret : a.returns pins) (j : Fin 3) :
    natAt (a.caller.pinVal W a.side) (a.resultPin+255*j.val) = natAt (a.group.pinVal W a.instanceIndex) (pins j) := by
  apply congrArg BitVec.toNat
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  have eqn := roundReturnBit sat wireOk ⟨255*j.val+k,by have := j.isLt;omega⟩
  have h := beq_iff_eq.mp (List.all_eq_true.mp (List.all_eq_true.mp ret j (List.mem_finRange _)) k (List.mem_range.mpr hk))
  rw [h] at eqn
  simpa only [Canonical.value,decode_bit _ _ hk,consecutive,parity,wire,eval,ChipGroup.pinVal,Bool.xor_false,Nat.add_assoc] using eqn

def atInput (a : RoundSite) {n : Nat} (W : Witness n) (v : V) :=
  ∀ j : Fin 3, natAt (a.group.pinVal W a.instanceIndex) (operandPin j.val) = (v j).val

private theorem initialMatches (w : Nat → Bool) (xs : Array F) (n : Nat) (size : n=xs.size)
    (values : ∀ j < n, natAt w (1+255*j) = xs[j]!.val) : Matches w (Cursor.begin n).regs xs := by
  apply Array.ext
  · simpa [Cursor.begin] using size
  · intro j hl _
    have h : j<n := by simpa [Cursor.begin] using hl
    have hj : j<xs.size := by omega
    simpa [Cursor.begin,h,hj] using values j h

private def sparseArgs (v c : V) (m : M) := arguments v c ++ #[m 0 1,m 0 2,m 1 0,m 2 0]

private theorem inputsFull {C : ChipCircuit} {pub : Witness C.publicWords} {W : Witness C.numWords}
    (sat : C.Satisfies pub W) {a : RoundSite} {ix : PortIndex} {s : Schedule} (wireOk : a.check s C ix)
    (v : V) (input : atInput a W v) : Matches (a.group.pinVal W a.instanceIndex) (Cursor.begin 6).regs
      (arguments v (s.round a.index).add) := by
  apply initialMatches _ (arguments v (s.round a.index).add) 6 rfl
  have h (i : Fin 3) := roundWord sat wireOk i.val (by have := i.isLt;omega)
  intro j hj
  interval_cases j
  · exact input 0
  · exact input 1
  · exact input 2
  · exact h 0
  · exact h 1
  · exact h 2

private theorem inputsSparse {C : ChipCircuit} {pub : Witness C.publicWords} {W : Witness C.numWords}
    (sat : C.Satisfies pub W) {a : RoundSite} {ix : PortIndex} {s : Schedule} (wireOk : a.check s C ix)
    (sp : a.sparse = true) (v : V) (input : atInput a W v) :
    Matches (a.group.pinVal W a.instanceIndex) (Cursor.begin 10).regs (sparseArgs v (s.round a.index).add (s.round a.index).mix) := by
  apply initialMatches _ (sparseArgs v (s.round a.index).add (s.round a.index).mix) 10 rfl
  have h (i : Fin 7) := roundWord sat wireOk i.val (by simp only [RoundSite.extra,sp,ite_true];exact i.isLt)
  intro j hj
  interval_cases j
  · exact input 0
  · exact input 1
  · exact input 2
  · exact h 0
  · exact h 1
  · exact h 2
  · exact h 3
  · exact h 4
  · exact h 5
  · exact h 6

def Program.resultPin (p : Program) (j : Fin 3) := p.finish.regs[p.result j]!

theorem ordinaryFull {C : ChipCircuit} {pub : Witness C.publicWords} {W : Witness C.numWords}
    (sat : C.Satisfies pub W) (placed : checkFramePlacement C.numPackets 0 C.groups.toList) {a : RoundSite}
    (member : a.group ∈ C.groups.toList) (active : a.instanceIndex < a.group.invocations) {ix iy : PortIndex}
    {s : Schedule} (wireOk : a.check s C ix) (tuned : Bool) {use : Nat → ChildUse}
    (program : (full (s.round a.index).mix tuned).check {a.definition with body := a.group.body})
    (calls : PlacedCalls C iy a.group a.instanceIndex use (full (s.round a.index).mix tuned).ops (Cursor.begin 6))
    (returns : a.returns (full (s.round a.index).mix tuned).resultPin)
    {v : V} (input : atInput a W v) (j : Fin 3) :
    natAt (a.caller.pinVal W a.side) (a.resultPin+255*j.val) =
      (((s.round a.index).mix *ᵥ sbox true (v+(s.round a.index).add)) j).val := by
  rw [returnedWord sat wireOk returns]
  have h := inputsFull sat wireOk v input
  cases tuned <;> exact (program_from_calls sat placed member active program calls h j).trans
    (congrArg (fun v : V => (v j).val) (full_eval _ _ _ _))

def sparseMix (m : M) : M := !![m 0 0,m 0 1,m 0 2;m 1 0,1,0;m 2 0,0,1]

theorem ordinarySparse {C : ChipCircuit} {pub : Witness C.publicWords} {W : Witness C.numWords}
    (sat : C.Satisfies pub W) (placed : checkFramePlacement C.numPackets 0 C.groups.toList) {a : RoundSite}
    (member : a.group ∈ C.groups.toList) (active : a.instanceIndex < a.group.invocations) {ix iy : PortIndex}
    {s : Schedule} (wireOk : a.check s C ix) (sp : a.sparse = true) {use : Nat → ChildUse}
    (mix : sparseMix (s.round a.index).mix = (s.round a.index).mix)
    (program : (sparseRound ((s.round a.index).mix 0 0)).check {a.definition with body := a.group.body})
    (calls : PlacedCalls C iy a.group a.instanceIndex use (sparseRound ((s.round a.index).mix 0 0)).ops (Cursor.begin 10))
    (returns : a.returns (sparseRound ((s.round a.index).mix 0 0)).resultPin)
    {v : V} (input : atInput a W v) (j : Fin 3) :
    natAt (a.caller.pinVal W a.side) (a.resultPin+255*j.val) =
      (((s.round a.index).mix *ᵥ sbox false (v+(s.round a.index).add)) j).val := by
  rw [returnedWord sat wireOk returns]
  have h := program_from_calls sat placed member active program calls (inputsSparse sat wireOk sp v input) j
  simp only [sparseArgs,sparse_eval] at h
  rw [←mix]
  exact h

end Ironwood.R1CS.Circuit.JoinSplit.PoseidonProof
