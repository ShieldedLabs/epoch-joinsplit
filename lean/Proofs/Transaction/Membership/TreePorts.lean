import Proofs.Transaction.Membership.TreeHash
import Proofs.Compiler.Wiring.Copies

/-! Physical copy constraints supplying the Recovery JoinSplit tree domain
and BLAKE3 control words. The remaining sixteen input words are the message. -/
namespace Ironwood.R1CS.Circuit.JoinSplit
open HashBased HashBased.BLAKE3 HashBased.BLAKE3.Pins Epoch.Certified.DirectHash

private def fixedBit (l : CopyLane) (C : ChipCircuit) (a : BitRef) (v : Bool) : Bool :=
  let expected := if v then #[⟨0,0⟩,a] else #[a]
  decide (l.port < C.numPorts) && (C.ports[l.port]?.getD default).toPacketRow l.lane == expected

private theorem fixedBit_sound {l : CopyLane} {C : ChipCircuit} {a : BitRef} {v : Bool}
    {pub : Witness C.publicWords} {W : Witness C.numWords} (sat : C.Satisfies pub W)
    (ok : fixedBit l C a v) : W.bit a.word a.bit = v := by
  obtain ⟨hp,row⟩ := Bool.and_eq_true_iff.mp ok
  have h := congrArg (fun w : Ironwood.R1CS.Word => w.getLsbD l.lane.val) (sat.2.2 ⟨l.port,of_decide_eq_true hp⟩)
  change (evalPacketRow W _).getLsbD l.lane.val = (0#64).getLsbD l.lane.val at h
  rw [evalPacketRow_getLsbD, BitVec.getLsbD_zero] at h
  change evalBitForm W ((C.ports[l.port]?.getD default).toPacketRow l.lane) = false at h
  rw [beq_iff_eq.mp row] at h
  cases v with
  | false => simpa [evalBitForm] using h
  | true =>
    have pair : W.bit 0 0 = W.bit a.word a.bit := by simpa [evalBitForm] using h
    exact pair.symm.trans sat.1.2.2.1

abbrev ConstantPorts := BitRef → CopyLane

def checkFixedWord (C : ChipCircuit) (g : ChipGroup) (i base : Nat)
    (v : BitVec 32) (port : ConstantPorts) : Bool :=
  (List.finRange 32).all fun k =>
    let r := g.pinRef i (base+k.val)
    fixedBit (port r) C r (v.getLsbD k.val)

private theorem fixedWord_sound {C : ChipCircuit} {g : ChipGroup} {i base : Nat}
    {v : BitVec 32} {port : ConstantPorts} (positive : 0 < base) (ok : checkFixedWord C g i base v port)
    {pub : Witness C.publicWords} {W : Witness C.numWords} (sat : C.Satisfies pub W) :
    word (g.pinVal W i) (pins base) = v := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  have h := fixedBit_sound sat (List.all_eq_true.mp ok ⟨j,hj⟩ (List.mem_finRange _))
  rw [word_bit _ _ _ hj]
  simpa [pins,eval,ChipGroup.pinVal, Nat.ne_of_gt positive] using h

def treeContext (index : Fin 33) : String :=
  if index.val = 0 then "Zcash Ironwood recovery leaf v1"
  else s!"Zcash Ironwood recovery interior node v1, level {index.val-1}"

def checkTreePorts (C : ChipCircuit) (g : ChipGroup) (i : Nat) (ctx : String)
    (port : ConstantPorts) : Bool :=
  let key := treeKey ctx
  let fixed := fun addr val => checkFixedWord C g i addr val port
  (List.finRange 8).all (fun j => fixed (1+32*j.val) (key.get j)) &&
    fixed 769 0 && fixed 801 0 && fixed 833 64 && fixed 865 75

/-- Every checked invocation returns the specified domain-separated hash of its
physical 64-byte message. Key, counter, block length and flags all follow from
packed circuit satisfaction. -/
theorem placedTreeHash {C : ChipCircuit} {g : ChipGroup} {i : Nat} {ctx : String}
    {port : ConstantPorts} (layout : checkFramePlacement C.numPackets 0 C.groups.toList)
    (member : g ∈ C.groups.toList) (active : i < g.invocations) (chip : Blake3.Aligned.check g.body)
    (constants : checkTreePorts C g i ctx port) {pub : Witness C.publicWords} {W : Witness C.numWords}
    (sat : C.Satisfies pub W) (p : Fin 256) :
    g.pinVal W i (Blake3.Aligned.outputPin p) =
      ((RecoveryJoinSplit.deriveKey ctx (messageBytes (g.pinVal W i)).toArray).toArray[p.val/8]?.getD 0).toNat.testBit (p.val%8) := by
  simp only [checkTreePorts,Bool.and_eq_true] at constants
  obtain ⟨⟨⟨⟨key,lo⟩,hi⟩,len⟩,flags⟩ := constants
  apply treeHash_output chip (C.frameHolds_of_checkedPlacement layout sat member active) sat.1.2.2.1 ctx (messageBytes (g.pinVal W i))
  · funext j
    exact fixedWord_sound (by omega) (List.all_eq_true.mp key j (List.mem_finRange j)) sat
  · exact messageBytes_words _
  · exact fixedWord_sound (by decide) lo sat
  · exact fixedWord_sound (by decide) hi sat
  · exact fixedWord_sound (by decide) len sat
  · exact fixedWord_sound (by decide) flags sat

/-- The two spec-level applications fix the byte order and the relationship
between a call index and its Orchard domain, including the level in the tag. -/
theorem leaf_domain (cmx rho : RecoveryJoinSplit.Base) :
    RecoveryJoinSplit.deriveKey (treeContext 0) ((le 32 cmx.val ++ le 32 rho.val).toArray) =
      RecoveryJoinSplit.leafHash cmx rho := rfl

theorem parent_domain (level : Fin 32) (left right : Digest) :
    RecoveryJoinSplit.deriveKey (treeContext ⟨level.val+1, by omega⟩) (left ++ right).toArray =
      RecoveryJoinSplit.parentHash level.val left right := by
  simp [treeContext,RecoveryJoinSplit.parentHash]

end Ironwood.R1CS.Circuit.JoinSplit
