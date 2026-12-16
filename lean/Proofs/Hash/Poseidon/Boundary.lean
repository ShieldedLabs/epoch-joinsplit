import Proofs.Hash.Poseidon.ChildPorts
import Proofs.Arithmetic.Field.Add

/-! Input nk and rho and the x-coordinate returned from the final Poseidon
round to the nullifier's field addition. -/
namespace Ironwood.R1CS.Circuit.JoinSplit.PoseidonProof
open PackedAdder RecoveryBlake2

structure Boundary where
  input : ChipGroup
  permutation : ChipGroup
  side : Nat
  rho : Nat
  lastResult : Nat
  parentResult : Nat

def Boundary.wordPair (a : Boundary) (j : Fin 3) : FieldAdd.Coordinate × FieldAdd.Coordinate :=
  match j.val with
  | 0 => (⟨a.input,a.side,1⟩,⟨a.permutation,a.side,1⟩)
  | 1 => (⟨a.input,a.side,a.rho⟩,⟨a.permutation,a.side,256⟩)
  | _ => (⟨a.permutation,a.side,a.lastResult⟩,⟨a.input,a.side,a.parentResult⟩)

def Boundary.check (a : Boundary) (C : ChipCircuit) (ix : PortIndex) : Bool :=
  (List.finRange 3).all fun j =>
    let (src,dst) := a.wordPair j
    (List.finRange 255).all fun k => bound C ix (dst.ref k.val) [src.ref k.val]

def Boundary.requests (a : Boundary) : Array Refs := Id.run do
  let mut rs := #[]
  for j in List.finRange 3 do
    let (src,dst) := a.wordPair j
    for k in [:255] do rs := rs.push (equation (dst.ref k) [src.ref k])
  return rs

theorem nullifierWord {C : ChipCircuit} {pub : Witness C.publicWords} {W : Witness C.numWords}
    (sat : C.Satisfies pub W) {b : Boundary} {ix} (ok : b.check C ix) (j : Fin 3) :
    (b.wordPair j).2.read W = (b.wordPair j).1.read W := by
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  have h := bound_sound sat (List.all_eq_true.mp (List.all_eq_true.mp ok j (List.mem_finRange _))
    ⟨k,hk⟩ (List.mem_finRange _))
  change W.bit ((b.wordPair j).2.ref k).word ((b.wordPair j).2.ref k).bit = eval W [(b.wordPair j).1.ref k] at h
  simpa only [FieldAdd.Coordinate.read,Canonical.value,decode_bit _ _ hk,consecutive,parity,Bool.xor_false,
    ChipGroup.pinVal,FieldAdd.Coordinate.ref,eval] using h

def boundaries (defs : Array ChipDef) (input perm : ChipGroup) (rho : Nat) : Option (Array Boundary) := do
  let d ← defs.find? (fun d => d.body.name == "jsPoseidon")
  let i ← defs.find? (fun d => d.body.name == "jsInput")
  let some last := d.calls.back? | none
  let #[call] := i.calls.filter (fun c => c.callee == "jsPoseidon") | none
  guard (last.callee == "jsPoseidonFull" && last.retBits == 765 && last.retPin > 0 &&
    d.output == Array.ofFn (fun k : Fin 255 => #[last.retPin+k.val]) && input.invocations == 2 && perm.invocations == 2)
  return #[⟨input,perm,0,rho,last.retPin,call.retPin⟩,⟨input,perm,1,rho,last.retPin,call.retPin⟩]

end Ironwood.R1CS.Circuit.JoinSplit.PoseidonProof
