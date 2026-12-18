import Proofs.Recovery.FrameGates
import Proofs.Recovery.Soundness
import Proofs.Transaction.Assembly.Root
import Proofs.Hash.Sinsemilla.Sequential.Transfer

/-! All five Sinsemilla chains share the packed witness with their key and
note callers. Full circuit satisfaction remains open. -/
namespace Ironwood.Recovery
open R1CS R1CS.Circuit R1CS.Circuit.JoinSplit
open RecoveryJoinSplit
open PositionalPorts PositionalPorts.CachedDouble PositionalPorts.TransferHash
open RecoveryJoinSplit.Orchard PoseidonProof
attribute [local irreducible] parameters keys expandSeed sinsemillaHash Statement.encode

open TransferPrf TransferInputs TransferInputs.TransferAddition
attribute [local irreducible] noteOperands
set_option maxRecDepth 8192

/-- Only the final result of each chain occupies caller pins. -/
def OpeningPlan.caller {C g} (p : OpeningPlan C g) (W : Witness C.numWords) (q : TransferHash) :=
  (Batch.parent g.keys p.note.group q).group.pinVal W (index q)

def OpeningPlan.HashAt {C g} (p : OpeningPlan C g) (family : Family C) (s : Statement)
    (t : Transfer) (W : Witness C.numWords) (q : TransferHash) (v : HashValues (Shape q)) :=
  let m := Shape q
  let w := p.caller W q
  m.bits w = preimage s t q ∧
  PointAt w (resultPin q) (sinsemillaHash parameters m.initial (preimage s t q)) ∧
  Built family m w v ∧
  CachedDouble.Copies (v (source m (last m))) (sourcePin family m (last m)) w (resultPin q)

def OpeningPlan.Hashes {C g} (p : OpeningPlan C g) (b : Batch C) (s : Statement)
    (t : Transfer) (W : Witness C.numWords) :=
  (∃ v, b.Written v W ∧ ∀ q, p.HashAt b.family s t W q (v q)) ∧
  (∀ u, let a := b.loc u
        a.group.body.LocalHolds (a.group.pinVal W a.index)) ∧
  ∀ q, b.Wires g.keys p.note.group q W

private theorem notePins {cm s t j w} (v : NoteParent.Values cm s t j w) :
    let (o,pk,rho) := noteOperands s t j
    (Message.note 1601).bits w = noteMessage o pk rho ∧
      PointAt w 2624 (sinsemillaHash parameters parameters.qNote (noteMessage o pk rho)) := by
  obtain ⟨fields,rho,psi⟩ := v.hashOperands
  constructor
  · rw [NoteInput.hashMessage,fields,rho,psi]
    rfl
  intro k
  have h := v 10 k.val k.isLt
  change w (2624+k.val) = pointBit (notePair s t j).1 k.val at h
  rw [pointBit,Fin.ofNat_val_eq_self] at h
  exact h

private theorem keyPins {l s t w} (v : KeyParent.Values l s t w) :
    (Shape .key).bits w = preimage s t .key ∧
      PointAt w (resultPin .key) (sinsemillaHash parameters (Shape .key).initial (preimage s t .key)) := by
  obtain ⟨auth,nk⟩ := v.hashOperands
  constructor
  · rw [Shape,site,KeyDerivation.message,auth,nk]
    rfl
  intro k
  have h := v 17 k.val k.isLt
  change w (4352+k.val) = pointBit (viewPair s t false).1 k.val at h
  rw [pointBit,Fin.ofNat_val_eq_self] at h
  exact h

private theorem callerPins {C g slots s t} {p : OpeningPlan C g} {W : Witness C.numWords}
    (installed : p.Installed slots s t W) (q : TransferHash) :
    let m := Shape q
    let w := p.caller W q
    m.bits w = preimage s t q ∧
      PointAt w (resultPin q) (sinsemillaHash parameters m.initial (preimage s t q)) := by
  cases q with
  | key => exact keyPins installed.1.keyFrame.fields
  | input i =>
    have h := notePins (installed.1.notes.args (invocation i true))
    rw [inputOperands] at h
    exact h
  | output i =>
    have h := notePins (installed.1.notes.args (invocation i false))
    rw [outputOperands] at h
    exact h

/-- The same hash values work before and after the child batches are packed. -/
theorem transferHashesComplete {C} (c : Certificate C) {s t} (valid : RecoveryJoinSplit.opens parameters s t)
    {p : OpeningPlan C c.root.groups} {W : Witness C.numWords}
    (installed : p.Installed c.root.root.copies s t W) (q : TransferHash) :
    ∃ v, ∀ U, p.Installed c.root.root.copies s t U → p.HashAt c.hashes.family s t U q v := by
  let m := Shape q
  let w := p.caller W q
  let out := sinsemillaHash parameters m.initial (preimage s t q)
  have caller := callerPins installed q
  have safe := (Sequential.sequential_iff ..).mpr valid.2
  have ok : Legal m (preimage s t q) := List.all_eq_true.mp safe q (everyHash q)
  have h : Sequential.hash parameters m.initial (m.bits w) = some out := by
    rw [caller.1]
    exact (Sequential.hash_value ..).mp ok
  obtain ⟨v,built,output⟩ := hashComplete c.hashes.family m w h
  refine ⟨v,fun U now => ?_⟩
  have dst := callerPins now q
  exact ⟨dst.1,dst.2,built.congr (caller.1.trans dst.1.symm),fun k => (output k).trans (dst.2 k).symm⟩

/-- A single packed assignment contains the original transfer, its public
prefix, the root and note calls, both paths, all key and note expansions
and the hash, permutation and scalar multiplication batches. All packet
equations hold. The individual wiring proofs cover a subset of the copies. -/
theorem openingComplete {C} (c : Certificate C) {s t} (valid : RecoveryJoinSplit.opens parameters s t) :
    ∃ (W : Witness C.numWords) (p : OpeningPlan C c.root.groups),
      C.toInstance.PublicHolds (Public.packFor c.publicSize s.encode) W ∧
      (∀ r : Fin C.numPackets, evalPacketRow W (C.toInstance.a r) &&&
        evalPacketRow W (C.toInstance.b r) = evalPacketRow W (C.toInstance.c r)) ∧
      extract c s.encode W = some (s,t) ∧
      Tuned.Root c.root.groups c.root.root.copies 1024 s t W ∧
      p.Installed c.root.root.copies s t W ∧
      Path.Wired c.root.groups.path p.hash p.ports p.constants W ∧
      p.Hashes c.hashes s t W ∧ p.FixedReturns W ∧
      p.children.blind.Copies c.root.groups p.note.group p.cm W ∧ p.children.Installed valid.1 W := by
  obtain ⟨a⟩ := c.opening
  obtain ⟨old,prior⟩ := a.start valid.1
  choose v filled using transferHashesComplete c valid prior
  have localGates q j := (filled q old prior).2.2.1.localGates j
  obtain ⟨W,installed,children,pins⟩ := a.build valid.1 prior v (fun q j => (localGates q j).1)
  have gates := c.hashes.gates pins c.root.placement.pins (fun q j => (localGates q j).2)
  have copies (q) := c.hashes.place c.root.groups.keys a.plan.note.group q (a.wiring q) pins
    ((filled q W installed).2.2.1.wiring (filled q W installed).2.2.2)
  have returns : a.plan.FixedReturns W := by
    intro i
    apply FixedLookup.Caller.place _ _ (a.returns i) (children.fixed.scalars i)
    exact FixedLookup.Caller.correct (notes := a.plan.note.group) installed.1.keyFrame.fields
      installed.1.notes.args installed.2.1 installed.2.2.1 i
  have blind := a.plan.children.blind.copies _ _ _ a.blind children.additions
    (Blinding.ready installed.1.keyFrame.fields installed.1.notes.args installed.2.1)
  have root := Tuned.rootOfOpening a.extra installed
  have frames := installed.1.rest
  have schedule := (OpeningPlan.parentGates installed).append (children.gates gates)
  have all := schedule.all c.root.placement.words a.covered
  exact ⟨W,a.plan,frames.publicBytes,C.gates_of_checkedFrames W c.root.placement.packets all,
    root.decoded,root,installed,
    a.plan.paths.copies frames.membership frames.publicBytes.2.2.1,
    ⟨⟨v,pins,fun q => filled q W installed⟩,gates,copies⟩,returns,blind,children⟩

end Ironwood.Recovery
