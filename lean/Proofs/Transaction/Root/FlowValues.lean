import Proofs.Transaction.Assembly.RoundtripExport

namespace Ironwood.R1CS.Circuit.JoinSplit.TransferInputs
open RecoveryJoinSplit HashBased PoseidonProof

theorem prefixValue {C : ChipCircuit} {size : C.publicWords=26} {s : Statement} {W : Witness C.numWords}
    (p : C.toInstance.PublicHolds (Public.packFor size s.encode) W) (start k : Nat) (bound : start+k<1600) :
    BitRefValue W (publicBus start k)=Path.byteBitAt s.encode (start+k) := by
  rw [Public.prefixBitOfPublic size _ p start k bound]
  unfold Path.byteBitAt
  rw [Array.getElem?_eq_getElem (by simp;omega),Option.getD_some]
  rfl

theorem anchorBit (s : Statement) {k : Nat} (hk : k<256) : Path.byteBitAt s.encode k=Path.byteBitAt s.anchor k := by
  have hi : k/8<32 := by omega
  have eqn : s.encode[k/8]'(by omega)=s.anchor[k/8] := by
    unfold Statement.encode
    repeat rw [Vector.getElem_append_left (by omega)]
  unfold Path.byteBitAt
  rw [Array.getElem?_eq_getElem (by simp;omega),Array.getElem?_eq_getElem (by simp;omega)]
  exact congrArg (fun u : UInt8 => u.toNat.testBit (k%8)) eqn

theorem netBit (s : Statement) {k : Nat} (hk : k<64) : Path.byteBitAt s.encode (1280+k)=s.net.getLsbD k := by
  simp only [Statement.encode,NoteInput.bytes_append]
  simp (disch := omega) [NoteInput.le_bit 8 k s.net.isLt, BitVec.getLsbD]; omega

attribute [local irreducible] Orchard.parameters openNote keys Statement.encode

theorem inputCommitment {g : RootGroups} {t j w} (a : InputValues g.pins t j w) (k : Fin 255) :
    w (g.pins.inputCmx+k.val)=(RootWitness.opened t j).cmx.val.testBit k.val := by
  have h := a 8 k.val (by change k.val<765;omega)
  change w (g.pins.inputCmx+k.val)=noteReturn _ k.val at h
  rw [noteReturn,ite_eq_left (by omega : k.val<510),KeyParent.akBit _ k] at h
  exact h

theorem outputCommitmentBit {g : RootGroups} {s t j w} (a : OutputValues g.pins s t j w)
    (opening : transferRules Orchard.parameters s t) (k : Fin 255) :
    w (g.pins.outputCmx+k.val)=(outputCommitment Orchard.parameters (t.outputs j) (RootWitness.opened t j).nf).val.testBit k.val := by
  have h := a 5 k.val (by change k.val<765;omega)
  change w (g.pins.outputCmx+k.val)=noteReturn _ k.val at h
  rw [noteReturn,ite_eq_left (by omega : k.val<510),KeyParent.akBit _ k] at h
  have nf : s.nullifier j=(RootWitness.opened t j).nf := (opening.2.2 j).2.2.2.1
  rw [nf] at h
  exact h

theorem keyInput {pins t j w} (a : InputValues pins t j w) (f : Fin 3) (k : Fin 255) :
    w (1+255*f.val+k.val)=(KeyParent.keyWord (keys Orchard.parameters t.spendingKey) (Fin.ofNat 4 (1+f.val))).val.testBit k.val := by
  have h := a 0 (255*f.val+k.val) (by change 255*f.val+k.val<765;omega)
  change w (1+(255*f.val+k.val))=(KeyParent.keyWord _ (Fin.ofNat 4 (1+(255*f.val+k.val)/255))).val.testBit ((255*f.val+k.val)%255) at h
  simpa only [Nat.add_assoc,show (255*f.val+k.val)/255=f.val by omega,show (255*f.val+k.val)%255=k.val by omega] using h

theorem keyRelay {s t w} (a : RootWitness.Values s t w) (f : Fin 3) (k : Fin 255) :
    w (1856+255*f.val+k.val)=(KeyParent.keyWord (keys Orchard.parameters t.spendingKey) (Fin.ofNat 4 (1+f.val))).val.testBit k.val := by
  have h := a 1 (255+255*f.val+k.val) (by change 255+255*f.val+k.val<1020;omega)
  change w (1601+(255+255*f.val+k.val))=(KeyParent.keyWord _ (Fin.ofNat 4 ((255+255*f.val+k.val)/255))).val.testBit ((255+255*f.val+k.val)%255) at h
  simpa only [show 1601+(255+255*f.val+k.val)=1856+255*f.val+k.val by omega,
    show (255+255*f.val+k.val)/255=1+f.val by omega,show (255+255*f.val+k.val)%255=k.val by omega] using h

end Ironwood.R1CS.Circuit.JoinSplit.TransferInputs
