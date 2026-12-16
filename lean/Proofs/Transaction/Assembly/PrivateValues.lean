import Proofs.Transaction.Root.Witness

namespace Ironwood.R1CS.Circuit.JoinSplit.TransferInputs
open HashBased RecoveryJoinSplit PackedAdder PositionalPorts PointFrame PoseidonProof

def inputRegion (p : ReturnPins) (i : Fin 13) : BusWriter.Region := match i.val with
  | 0 => ⟨1,765⟩
  | 1 => ⟨766,1⟩
  | 2 => ⟨769,512⟩
  | 3 => ⟨3841,256⟩
  | 4 => ⟨4097,64⟩
  | 5 => ⟨4161,256⟩
  | 6 => ⟨4673,255⟩
  | 7 => ⟨4928,510⟩
  | 8 => ⟨p.inputCmx,765⟩
  | 9 => ⟨p.nf,255⟩
  | 10 => ⟨p.nf-765,510⟩
  | 11 => ⟨p.nf-255,255⟩
  | _ => ⟨p.nf+255,255⟩

def outputRegion (p : ReturnPins) (i : Fin 6) : BusWriter.Region := match i.val with
  | 0 => ⟨1,255⟩
  | 1 => ⟨257,512⟩
  | 2 => ⟨3329,512⟩
  | 3 => ⟨6401,256⟩
  | 4 => ⟨6657,64⟩
  | _ => ⟨p.outputCmx,765⟩

def coordinate (p : Point) (k : Nat) := if k<256 then (PointAddition.coordinates p).1.val.testBit k
  else (PointAddition.coordinates p).2.val.testBit (k-256)

def noteReturn (cm : Point × Base) (k : Nat) := if k<510 then
  coordBit (PointAddition.coordinates cm.1) (Fin.ofNat 510 k) else cm.2.val.testBit (k-510)

def inputData (t : Transfer) (j : Fin 2) (i : Fin 13) (k : Nat) :=
  let val := t.inputs j
  let key := keys Orchard.parameters t.spendingKey
  let ivk := if val.internal then key.internalIvk else key.externalIvk
  let pk := NoteInput.recipient key val.toInputNote
  match i.val with
  | 0 => (KeyParent.keyWord key (Fin.ofNat 4 (1+k/255))).val.testBit (k%255)
  | 1 => val.internal
  | 2 => coordinate val.gd k
  | 3 => Path.byteBitAt val.seed k
  | 4 => val.value.getLsbD k
  | 5 => val.rho.val.testBit k
  | 6 => ivk.val.testBit k
  | 7 => coordBit (PointAddition.coordinates pk) (Fin.ofNat 510 k)
  | 8 => noteReturn (openNote Orchard.parameters val.toOpening pk val.rho) k
  | 9 => (RootWitness.opened t j).nf.val.testBit k
  | 10 => TransferAddition.pointBit (TransferAddition.nfPair t j).2 k
  | 11 => TransferAddition.squareBit (TransferAddition.nfPair t j).1 k
  | _ =>
    let a := TransferAddition.nfPair t j
    TransferAddition.pointBit (a.1.add a.2) (255+k)

def outputData (s : Statement) (t : Transfer) (j : Fin 2) (i : Fin 6) (k : Nat) :=
  let val := t.outputs j
  match i.val with
  | 0 => (s.nullifier j).val.testBit k
  | 1 => coordinate val.gd k
  | 2 => coordinate val.pk k
  | 3 => Path.byteBitAt val.seed k
  | 4 => val.value.getLsbD k
  | _ => noteReturn (openNote Orchard.parameters val.toOpening val.pk (s.nullifier j)) k

def InputValues (pins : ReturnPins) (t : Transfer) (j : Fin 2) (w : Nat → Bool) :=
  ∀ (i : Fin 13) k, k<(inputRegion pins i).width → w ((inputRegion pins i).start+k)=inputData t j i k

def OutputValues (pins : ReturnPins) (s : Statement) (t : Transfer) (j : Fin 2) (w : Nat → Bool) :=
  ∀ (i : Fin 6) k, k<(outputRegion pins i).width → w ((outputRegion pins i).start+k)=outputData s t j i k

private theorem privateBytes {w start} {n : Nat} {b : Bytes n} (bits : ∀ k<8*n, w (start+k)=Path.byteBitAt b k) :
    Epoch.Certified.Action.readBytes w start n=b := by
  apply Path.bytesEq;intro k hk;rw [Path.readBit _ _ _ _ hk,bits k hk]

private theorem privateAmount {w start} {v : BitVec 64} (bits : ∀ k : Fin 64, w (start+k.val)=v.getLsbD k.val) :
    NoteInput.amount w start=v := by
  apply BitVec.eq_of_getLsbD_eq;intro k hk
  simpa only [NoteInput.amount,decode_bit _ _ hk,consecutive,parity,Bool.xor_false] using bits ⟨k,hk⟩

local instance : NeZero baseModulus := ⟨by decide⟩
local instance : Fact baseModulus.Prime := ⟨Tangent.basePrime⟩

private theorem point {w : Nat → Bool} {site : PrivatePoint.Site} {p : Point} (curve : p.onCurve)
    (bits : ∀ k<512, w (PrivatePoint.Site.x site+k)=coordinate p k) : site.point w=p := by
  have x : natAt w site.x=(PointAddition.coordinates p).1.val := readsOfBits (fun i hi => by
    have h := bits i (by omega)
    simpa only [coordinate,ite_eq_left (by omega : i<256)] using h)
  have y : natAt w site.y=(PointAddition.coordinates p).2.val := readsOfBits (fun i hi => by
    have h := bits (256+i) (by omega)
    simpa only [coordinate,ite_eq_right (by omega : ¬256+i<256),Nat.add_sub_cancel_left,PrivatePoint.Site.y,Nat.add_assoc] using h)
  rw [PrivatePoint.Site.point,x,y,ZMod.natCast_zmod_val,ZMod.natCast_zmod_val]
  cases p with
  | identity => simp [PrivatePoint.decoded,PointAddition.coordinates]
  | affine a b => simp [PrivatePoint.decoded,PointAddition.coordinates,PallasGroup.affine_y_ne_zero curve]

attribute [local irreducible] keys openInput openNote Orchard.parameters

theorem InputValues.decode {pins t j w} (v : InputValues pins t j w) (curve : (t.inputs j).gd.onCurve) :
    NoteInput.inputNote w=(t.inputs j).toInputNote := by
  have gd : VariableBase.inputGd.point w=(t.inputs j).gd := point curve (fun k hk => v 2 k hk)
  have rk : natAt w NoteInput.input.rho=(t.inputs j).rho.val := readsOfBits (fun i hi => v 5 i (by change i<256;omega))
  have rho : baseFromNat (natAt w NoteInput.input.rho)=(t.inputs j).rho := by rw [rk];exact Fin.ext (Nat.mod_eq_of_lt (t.inputs j).rho.isLt)
  have seed : Epoch.Certified.Action.readBytes w NoteInput.input.seed 32=(t.inputs j).seed :=
    privateBytes (fun k hk => v 3 k hk)
  have amt : NoteInput.amount w NoteInput.input.value=(t.inputs j).value := privateAmount (fun k => v 4 k.val k.isLt)
  have scope : w 766=(t.inputs j).internal := v 1 0 (by exact Nat.zero_lt_one)
  unfold NoteInput.inputNote NoteInput.inputOpening
  rw [gd,seed,amt,scope,rho]

theorem OutputValues.decode {pins s t j w} (v : OutputValues pins s t j w) (gdCurve : (t.outputs j).gd.onCurve)
    (pkCurve : (t.outputs j).pk.onCurve) : NoteInput.outputNote w=t.outputs j := by
  have gd : NoteInput.outputGd.point w=(t.outputs j).gd := point gdCurve (fun k hk => v 1 k hk)
  have pk : NoteInput.outputPk.point w=(t.outputs j).pk := point pkCurve (fun k hk => v 2 k hk)
  have seed : Epoch.Certified.Action.readBytes w NoteInput.output.seed 32=(t.outputs j).seed :=
    privateBytes (fun k hk => v 3 k hk)
  have amt : NoteInput.amount w NoteInput.output.value=(t.outputs j).value := privateAmount (fun k => v 4 k.val k.isLt)
  unfold NoteInput.outputNote
  rw [gd,pk,seed,amt]

end Ironwood.R1CS.Circuit.JoinSplit.TransferInputs
