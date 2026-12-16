import Proofs.Transaction.Membership.Path
import Mathlib.Data.List.Perm.Basic

/-! Packed copy equations for every payload and returned digest in the
two Recovery JoinSplit tree paths. -/
namespace Ironwood.R1CS.Circuit.JoinSplit.Path
open HashBased

structure TreeGroups where
  path : ChipGroup
  hash : ChipGroup

/-- Index 0 is the leaf compression. Indices 1 through 32 hash two children. -/
def hashInvocation (side : Nat) (j : Fin 33) := 33*side+j.val

def portHolds (C : ChipCircuit) (l : CopyLane) (refs : List BitRef) : Bool :=
  decide (l.port < C.numPorts ∧ ((C.ports[l.port]?.getD default).toPacketRow l.lane).toList.Perm refs)

theorem port_sound {C : ChipCircuit} {pub : Witness C.publicWords} {W : Witness C.numWords}
    (sat : C.Satisfies pub W) {l : CopyLane} {refs} (ok : portHolds C l refs) :
    refs.foldl (fun a r => a ^^ W.bit r.word r.bit) false = false := by
  obtain ⟨active,perm⟩ := of_decide_eq_true ok
  have h := congrArg (fun v : Word => v.getLsbD l.lane.val) (sat.2.2 ⟨l.port,active⟩)
  change (evalPacketRow W _).getLsbD l.lane.val = (0#64).getLsbD l.lane.val at h
  rw [evalPacketRow_getLsbD,BitVec.getLsbD_zero] at h
  unfold evalBitForm at h
  rw [← Array.foldl_toList] at h
  let f := fun (a : Bool) (r : BitRef) => a ^^ W.bit r.word r.bit
  let : RightCommutative f := ⟨fun _ _ _ => Bool.xor_right_comm ..⟩
  exact (perm.foldl_eq (f := f) false).symm.trans h

inductive BusBit where
  | payload (j : Fin 33) (k : Fin 512)
  | digest (j : Fin 33) (k : Fin 256)

/-- A payload or return signal determines the entire parity equation at its
copy port, including the affine three-input expression for a right child. -/
def BusBit.refs (groups : TreeGroups) (side : Nat) : BusBit → List BitRef
  | .digest j k => [groups.hash.pinRef (hashInvocation side j) (Blake3.Aligned.outputPin k),
      groups.path.pinRef side (node j.val+k.val)]
  | .payload j k =>
    let h := groups.hash.pinRef (hashInvocation side j) (257+k.val)
    let p := groups.path.pinRef side
    if j.val = 0 then
      if k.val < 255 then [h,p (1+k.val)] else if k.val = 255 then [h]
      else if k.val < 511 then [h,p (256+(k.val-256))] else [h]
    else
      let t := j.val-1
      if k.val < 256 then [h,p (left t+k.val)] else
        let a := k.val-256
        [h,p (node t+a),p (sibling t+a),p (left t+a)]

abbrev PathPortIndex := List BitRef → CopyLane

def checkPorts (c : ChipCircuit) (groups : TreeGroups) (side : Nat) (port : PathPortIndex) : Bool :=
  (List.finRange 33).all fun j =>
    let check := fun sig =>
      let refs := BusBit.refs groups side sig
      portHolds c (port refs) refs
    (List.finRange 512).all (fun k => check (.payload j k)) &&
    (List.finRange 256).all (fun k => check (.digest j k))

private theorem checkedBit {C : ChipCircuit} {groups side port} (ok : checkPorts C groups side port)
    (sig : BusBit) : portHolds C (port (sig.refs groups side)) (sig.refs groups side) := by
  cases sig with
  | payload j k =>
    exact List.all_eq_true.mp ((Bool.and_eq_true_iff.mp (List.all_eq_true.mp ok j (List.mem_finRange j))).1) k (List.mem_finRange k)
  | digest j k =>
    exact List.all_eq_true.mp ((Bool.and_eq_true_iff.mp (List.all_eq_true.mp ok j (List.mem_finRange j))).2) k (List.mem_finRange k)

variable {C : ChipCircuit} {groups : TreeGroups} {side : Nat} {port : PathPortIndex}
variable {pub : Witness C.publicWords} {W : Witness C.numWords}

theorem digestBit (sat : C.Satisfies pub W) (ok : checkPorts C groups side port)
    (j : Fin 33) (k : Fin 256) :
    groups.path.pinVal W side (node j.val+k.val) =
      groups.hash.pinVal W (hashInvocation side j) (Blake3.Aligned.outputPin k) := by
  have h := port_sound sat (checkedBit ok (.digest j k))
  change ((false ^^ _) ^^ _) = false at h
  exact (by simpa [ChipGroup.pinVal] using h : _ = _).symm

theorem leafBit (sat : C.Satisfies pub W) (ok : checkPorts C groups side port) (k : Fin 512) :
    groups.hash.pinVal W (hashInvocation side 0) (257+k.val) =
      if k.val < 255 then groups.path.pinVal W side (1+k.val) else if k.val = 255 then false
      else if k.val < 511 then groups.path.pinVal W side (256+(k.val-256)) else false := by
  have h := port_sound sat (checkedBit ok (.payload 0 k))
  simp only [BusBit.refs,Fin.val_zero,↓reduceIte] at h
  split <;> rename_i h₁
  · simp [h₁,ChipGroup.pinVal] at h ⊢; exact h
  · split <;> rename_i h₂
    · simpa [h₁,h₂,ChipGroup.pinVal] using h
    · split <;> rename_i h₃ <;> simpa [h₁,h₂,h₃,ChipGroup.pinVal] using h

theorem parentBits (sat : C.Satisfies pub W) (ok : checkPorts C groups side port)
    (localSat : groups.path.body.LocalHolds (groups.path.pinVal W side)) (swaps : checkSwaps groups.path.body)
    (j : Fin 32) (k : Fin 256) :
    let w := groups.path.pinVal W side
    let h := groups.hash.pinVal W (hashInvocation side j.succ)
    (h (257+k.val) = if w (direction j.val) then w (sibling j.val+k.val) else w (node j.val+k.val)) ∧
    (h (257+(256+k.val)) = if w (direction j.val) then w (node j.val+k.val) else w (sibling j.val+k.val)) := by
  obtain ⟨l,r⟩ := swap_sound localSat swaps j k
  have lport := port_sound sat (checkedBit ok (.payload j.succ ⟨k.val,by omega⟩))
  have rport := port_sound sat (checkedBit ok (.payload j.succ ⟨256+k.val,by omega⟩))
  simp only [BusBit.refs,Fin.val_succ,Nat.add_one_ne_zero,Nat.add_one_sub_one,
    k.isLt,↓reduceIte,show ¬256+k.val<256 by omega,Nat.add_sub_cancel_left] at lport rport
  constructor
  · exact (by simpa [ChipGroup.pinVal] using lport : _ = _).trans l
  · refine Eq.trans ?_ r
    change ((((false ^^ _) ^^ _) ^^ _) ^^ _) = false at rport
    simpa [ChipGroup.pinVal,Bool.xor_assoc] using rport

end Ironwood.R1CS.Circuit.JoinSplit.Path
