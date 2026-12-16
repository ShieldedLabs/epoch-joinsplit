import Proofs.Transaction.Notes.Commitment
import Proofs.Hash.Sinsemilla.MessageDomain

namespace Ironwood.R1CS.Circuit.JoinSplit.NoteInput
open PositionalPorts PoseidonProof PackedAdder ParameterCheck PrfExport RecoveryBlake2 RecoveryJoinSplit
set_option maxRecDepth 8192
attribute [local irreducible] Orchard.parameters sinsemillaHash Point.scale openNote

/-- A frame invocation's private pins are addressed relative to this word. -/
def startWord (g : ChipGroup) (inv : Nat) := g.wordBase + inv * g.body.wordStride

theorem samePins {g h : ChipGroup} {i j : Nat} (same : startWord g i = startWord h j) {n} (W : Witness n) :
    g.pinVal W i = h.pinVal W j := by
  funext p
  unfold startWord at same
  simp only [ChipGroup.pinVal,ChipGroup.pinRef,same]

structure Hash (C : ChipCircuit) where
  group : ChipGroup
  inv : Nat
  msg : Message
  pin : Nat
  sound : Global C fun W => let w := group.pinVal W inv
    PointAt w pin (sinsemillaHash Orchard.parameters msg.initial (msg.bits w))

  domain : Global C fun W => TransferHash.Legal msg (msg.bits (group.pinVal W inv))

structure Blind (C : ChipCircuit) where
  group : ChipGroup
  inv : Nat
  left : Nat
  cm : Nat
  base : Fin 4
  scalarPin : Nat
  sound : Global C fun W => let w := group.pinVal W inv; ∀ p : Point, p.onCurve → PointAt w left p →
    PointAt w cm (p.add (((bases Orchard.parameters).get base).scale (RecoveryJoinSplit.scalar (natAt w scalarPin))))

private def resultBus (cm psi : Nat) := Array.ofFn (fun i : Fin 765 =>
  if i.val<510 then #[cm+i.val] else #[psi+(i.val-510)])

structure Certified (C : ChipCircuit) where
  group : ChipGroup
  inv : Nat
  cm : Nat
  psi : Nat
  chip : ChipDef
  abi : chip.output = resultBus cm psi
  sound : NoteInput.Result C group inv cm psi
  domain : Global C fun W => TransferHash.Legal (.note 1601) ((Message.note psi).bits (group.pinVal W inv))

theorem Certified.legal {C : ChipCircuit} (n : Certified C) {pub W} (sat : C.Satisfies pub W)
    (placed : checkFramePlacement C.numPackets 0 C.groups.toList)
    (o : Opening) (pk : Point) (rho : Base) (data : payload (n.group.pinVal W n.inv) = fields o.gd pk o.value)
    (rh : natAt (n.group.pinVal W n.inv) 577 = rho.val) (key : seed (n.group.pinVal W n.inv) = o.seed) :
    TransferHash.noteLegal o pk rho := by
  have ps := (n.sound sat placed o pk rho data rh key).2
  simp only [openNote] at ps
  have h := n.domain sat placed
  dsimp only at h
  rw [hashMessage,rh,data,ps] at h
  unfold TransferHash.noteLegal TransferHash.noteMessage
  exact h

/-- Every output of the checked note chip, including its public-to-caller psi
and the complete point later added into the nullifier. -/
theorem Certified.output {C : ChipCircuit} (note : Certified C) {pub W} (sat : C.Satisfies pub W)
    (placed : checkFramePlacement C.numPackets 0 C.groups.toList)
    (o : Opening) (pk : Point) (rho : Base) (data : payload (note.group.pinVal W note.inv) = fields o.gd pk o.value)
    (rh : natAt (note.group.pinVal W note.inv) 577 = rho.val) (key : seed (note.group.pinVal W note.inv) = o.seed)
    (k : Fin 765) :
    let w := note.group.pinVal W note.inv
    let result := openNote Orchard.parameters o pk rho
    parity w (note.chip.output[k.val]?.getD #[]).toList =
      if low : k.val<510 then PointFrame.coordBit (PointAddition.coordinates result.1) ⟨k.val,low⟩
      else result.2.val.testBit (k.val-510) := by
  obtain ⟨coord,ps⟩ := note.sound sat placed o pk rho data rh key
  dsimp only
  rw [note.abi,resultBus,Array.getElem?_ofFn,dite_eq_left k.isLt]
  split
  · rename_i h
    simpa only [ite_eq_left h,Option.getD_some,parity,Bool.xor_false] using coord ⟨k.val,h⟩
  · rename_i h
    simp only [Option.getD_some]
    change (_ ^^ false) = _
    rw [Bool.xor_false]
    exact PointFrame.readBit (a := (openNote Orchard.parameters o pk rho).2) ps (by have := k.isLt; omega)

def verifyNote {C : ChipCircuit} (hash : Hash C) (blind : Blind C) (chip : ChipDef)
    (compression : Body C RecoveryBlake2.check) (base : Body C (fun d => Reduction.check d baseModulus))
    (scalar : Body C (fun d => Reduction.check d scalarModulus)) (ix : PortIndex)
    (short long : Calls × Reducer) : Option (Certified C) := do
  match m : hash.msg with
  | .keys .. => none
  | .note psi =>
    let pin : PLift (psi = 1601) ← if h : psi = 1601 then some ⟨h⟩ else none
    let g := hash.group
    let i := hash.inv
    let cm := blind.cm
    if ok : startWord blind.group blind.inv = startWord g i ∧ blind.left = hash.pin ∧
        blind.base = 2 ∧ chip.output = resultBus cm psi then
      let a ← PrfExport.verify compression base (by decide) ix (noteRecord g i psi false) g i psi
        short.1.first short.2.retPin short.2.invocation
      let b ← PrfExport.verify compression scalar (by decide) ix (noteRecord g i psi true) g i blind.scalarPin
        long.1.first long.2.retPin long.2.invocation
      return ⟨g,i,cm,psi,chip,ok.2.2.2,by
        apply commitment (h := hash.pin) a.down b.down
        · intro pub W sat layout
          have h := hash.sound sat layout
          rw [m] at h
          exact h
        · intro pub W sat layout
          have v := blind.sound sat layout
          dsimp only at v
          rw [samePins ok.1 W,ok.2.1,ok.2.2.1] at v
          exact v,by
        intro pub W sat layout
        have legal := hash.domain sat layout
        rw [m,pin.down] at legal
        rw [pin.down]
        exact legal⟩
    else none

end Ironwood.R1CS.Circuit.JoinSplit.NoteInput
