import Proofs.Recovery.Soundness
import Proofs.Transaction.Assembly.Root
import Proofs.Hash.Sinsemilla.Sequential.Construction
import Proofs.Hash.Sinsemilla.Sequential.Transfer

/-! All five Sinsemilla chains take their inputs and return their results
on the packed key and note frames. Full circuit satisfaction remains open. -/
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
  let group := if q = .key then g.keys else p.note.group
  group.pinVal W (index q)

def OpeningPlan.Hashes {C g} (p : OpeningPlan C g) (family : Family C) (s : Statement)
    (t : Transfer) (W : Witness C.numWords) : Prop := ∀ q : TransferHash,
  let m := Shape q
  let w := p.caller W q
  m.bits w = preimage s t q ∧
  PointAt w (resultPin q) (sinsemillaHash parameters m.initial (preimage s t q)) ∧
  ∃ v : HashValues m, Built family m w v ∧
    CachedDouble.Copies (v (source m (last m))) (sourcePin family m (last m)) w (resultPin q)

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

/-- The decoder, both key scopes and all four note commitments use one
assignment. Only the internal hash frames are still local witnesses. -/
theorem transferHashesComplete {C} (c : Certificate C) {s t} (valid : RecoveryJoinSplit.opens parameters s t)
    {p : OpeningPlan C c.root.groups} {W : Witness C.numWords}
    (installed : p.Installed c.root.root.copies s t W) : p.Hashes c.family s t W := by
  intro q
  let m := Shape q
  let w := p.caller W q
  let out := sinsemillaHash parameters m.initial (preimage s t q)
  have caller : m.bits w = preimage s t q ∧ PointAt w (resultPin q) out := by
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
  have safe := (Sequential.sequential_iff ..).mpr valid.2
  have ok : Legal m (preimage s t q) := List.all_eq_true.mp safe q (by
    cases q with
    | key => simp [TransferHash.all]
    | input i | output i => fin_cases i <;> decide)
  have h : Sequential.hash parameters m.initial (m.bits w) = some out := by
    rw [caller.1]
    exact (Sequential.hash_value ..).mp ok
  obtain ⟨v,built,output⟩ := hashComplete c.family m w h
  exact ⟨caller.1,caller.2,v,built,fun k => (output k).trans (caller.2 k).symm⟩

/-- A single packed assignment contains the original transfer, its public
prefix, the root and note calls, both paths, all key and note expansions
and the permutation and scalar multiplication batches. This does not yet
cover every frame invocation and copy lane. -/
theorem openingComplete {C} (c : Certificate C) {s t} (valid : RecoveryJoinSplit.opens parameters s t) :
    ∃ (W : Witness C.numWords) (p : OpeningPlan C c.root.groups),
      C.toInstance.PublicHolds (Public.packFor c.publicSize s.encode) W ∧
      extract c s.encode W = some (s,t) ∧
      Tuned.Root c.root.groups c.root.root.copies 1024 s t W ∧
      p.Installed c.root.root.copies s t W ∧
      Path.Wired c.root.groups.path p.hash p.ports p.constants W ∧
      p.Hashes c.family s t W ∧ p.children.Installed valid.1 W := by
  obtain ⟨a⟩ := c.opening
  obtain ⟨W,installed,children⟩ := a.build valid.1
  have root := Tuned.rootOfOpening a.extra installed
  have frames := installed.1.rest
  exact ⟨W,a.plan,frames.publicBytes,root.decoded,root,installed,
    a.plan.paths.copies frames.membership frames.publicBytes.2.2.1,
    transferHashesComplete c valid installed,children⟩

end Ironwood.Recovery
