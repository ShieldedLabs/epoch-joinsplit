import Proofs.Arithmetic.Reduction.Correctness

/-! Match the reduced value to the caller's actual return bus for each of the
twelve uses in key expansion and note commitment evaluation. -/
namespace Ironwood.R1CS.Circuit.JoinSplit.Reduction
open PackedAdder RecoveryBlake2

def resultCheck (r : Reducer) (C : ChipCircuit) (ix : PortIndex) : Bool :=
  (List.finRange 255).all fun k => bound C ix (r.caller.pinRef r.callerIndex (r.resultPin+k.val))
    (wire r.group r.invocation (771+k.val))

def resultRequests (r : Reducer) : Array Refs := Array.ofFn fun k : Fin 255 =>
  equation (r.caller.pinRef r.callerIndex (r.resultPin+k.val)) (wire r.group r.invocation (771+k.val))

theorem resultCopied {C : ChipCircuit} {pub : Witness C.publicWords} {W : Witness C.numWords}
    (sat : C.Satisfies pub W) {r : Reducer} {ix} (ok : resultCheck r C ix) :
    (decode (r.caller.pinVal W r.callerIndex) (consecutive r.resultPin) 255).toNat = remainder (r.group.pinVal W r.invocation) := by
  apply congrArg BitVec.toNat
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have lane := bound_sound sat (List.all_eq_true.mp ok ⟨i,hi⟩ (List.mem_finRange _))
  simpa only [decode_bit _ _ hi,consecutive,parity,Bool.xor_false,ChipGroup.pinVal,wire,eval] using lane

theorem callerExpandSeedMod {C : ChipCircuit} {pub : Witness C.publicWords} {W : Witness C.numWords}
    (sat : C.Satisfies pub W) (layout : checkFramePlacement C.numPackets 0 C.groups.toList)
    (c : Calls) (member : c.group ∈ C.groups.toList) (body : c.group.body = c.chip.body)
    (chip : RecoveryBlake2.check c.chip) {ix} (active : c.first+c.lastIndex < c.group.invocations)
    (ok : c.checkCalls C ix) (r : Reducer) (out : r.check c C ix) (returnedValue : resultCheck r C ix)
    (d : ChipDef) (p : Nat) (frame : r.group.body = d.body) (used : r.group ∈ C.groups.toList)
    (within : r.invocation < r.group.invocations) (checked : Reduction.check d p) (small : p ≤ 2^255) :
    (decode (r.caller.pinVal W r.callerIndex) (consecutive r.resultPin) 255).toNat =
      RecoveryJoinSplit.expandSeed (Epoch.Certified.Action.readBytes (fun j => eval W (c.record.seed j)) 0 32)
        c.record.tag (Epoch.Certified.Action.readBytes (fun j => eval W (c.record.data j)) 0 c.record.size).toArray % p :=
  (resultCopied sat returnedValue).trans (expandSeedMod sat layout c member body chip active ok r out d p frame used within checked small)

end Ironwood.R1CS.Circuit.JoinSplit.Reduction
