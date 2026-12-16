import Proofs.Hash.Poseidon.PermutationParent
import Proofs.Hash.Poseidon.Opening

namespace Ironwood.R1CS.Circuit.JoinSplit.PoseidonProof
open CompiledWitness TransferPrf TransferInputs RecoveryJoinSplit RecoveryBlake2
open PermutationParent

def RoundBatch.offsets {C s} (r : RoundBatch C s) (i : Fin 64) := (r.frame (0,i)).site.resultPin

structure PermutationBatch {C s} (r : RoundBatch C s) where
  member : GroupMember C
  chip : ChipDef
  body : chip.body=member.group.body
  active : 2≤member.group.invocations
  bounded : member.group.body.checkPinBounds
  layout : Layout chip s r.offsets
  apart : ∀ j, (r.frame j).site.group.wordBase≠member.group.wordBase
  offsetsEq : ∀ j, (r.frame j).site.resultPin=r.offsets j.2

def PermutationBatch.load? {C s} (r : RoundBatch C s) (d : ChipDef) (tuned : Bool) : Option (PermutationBatch r) := do
  let m ← groupByName C "jsPoseidon"
  let chip := {d with body:=m.group.body}
  let layout ← layout? chip s r.offsets tuned
  if caps : 2≤m.group.invocations ∧ m.group.body.checkPinBounds then
    if apart : roundOrder.all (fun j => (r.frame j).site.group.wordBase != m.group.wordBase &&
        (r.frame j).site.resultPin==r.offsets j.2) then
      have ck j := Bool.and_eq_true_iff.mp (List.all_eq_true.mp apart j (roundCoverage j))
      return ⟨m,chip,rfl,caps.1,caps.2,layout,fun j => bne_iff_ne.mp (ck j).1,fun j => eq_of_beq (ck j).2⟩
  none

structure PermutationBatch.Installed {C s} {r : RoundBatch C s} (b : PermutationBatch r) (xy : Fin 2 → F×F)
    (W : Witness C.numWords) : Prop where
  gates : ∀ j : Fin 2, b.member.group.body.LocalHolds (b.member.group.pinVal W j.val)
  registers : ∀ j : Fin 2, let (x,y) := xy j
    ∃ w, Frame b.layout x y w ∧ ∀ p≤64*b.member.group.body.usedWords, b.member.group.pinVal W j.val p=w p

theorem PermutationBatch.installExact {C s} {r : RoundBatch C s} (b : PermutationBatch r) (xy : Fin 2 → F×F)
    {pub : Witness C.publicWords} (old : Witness C.numWords) (pu : C.toInstance.PublicHolds pub old)
    (prior : r.Installed xy old) (words : checkWords C.numWords C.publicWords C.groups.toList) :
    ∃ W, C.toInstance.PublicHolds pub W ∧ r.Installed xy W ∧ b.Installed xy W ∧
      ∀ h∈C.groups.toList, ∀ i<h.invocations, (∀ j : Fin 2, (b.member.group.wordBase,j.val)≠(h.wordBase,i)) →
        Same h.body (h.pinVal W i) (h.pinVal old i) := by
  have made (j : Fin 2) := b.layout.complete (xy j).1 (xy j).2
  let w := fun j => (made j).choose
  obtain ⟨W,publicOK,read,keep⟩ := installBatch old pu words (List.finRange 2) List.mem_finRange
    (fun _ => b.member.group) Fin.val w (fun _ => b.member.member) (fun j => j.isLt.trans_le b.active)
    (fun _ _ eqn => Fin.ext (congrArg Prod.snd eqn)) (fun j => (made j).choose_spec.unit)
  have untouched (h : ChipGroup) (hm : h∈C.groups.toList) (apart : h.wordBase≠b.member.group.wordBase) :
      Preserved old W h := fun i active => keep h hm i active (fun _ eqn => apart (congrArg Prod.fst eqn).symm)
  have same j := untouched _ (r.frame j).member (b.apart j) _ (r.frame j).active
  refine ⟨W,publicOK,⟨fun j e => ?_,fun j => ?_⟩,⟨fun j e => ?_,fun j => ⟨w j,(made j).choose_spec,read j⟩⟩,keep⟩
  · have ok := (r.frame j).bounds
    simp only [roundBounds,Bool.and_eq_true] at ok
    have eqn := localEq ok.1.1 (same j)
    exact (congrArg₂ Bool.and (eqn .a e) (eqn .b e)).trans ((prior.gateValues j e).trans (eqn .c e).symm)
  · obtain ⟨pins,ok,h⟩ := prior.registers j
    exact ⟨pins,ok,fun p hp => (same j p hp).trans (h p hp)⟩
  · have eqn := localEq b.bounded (read j)
    have active : b.member.group.body.LocalHolds (w j) := b.body ▸ (made j).choose_spec.gates
    exact (congrArg₂ Bool.and (eqn .a e) (eqn .b e)).trans ((active e).trans (eqn .c e).symm)

theorem PermutationBatch.install {C s} {r : RoundBatch C s} (b : PermutationBatch r) (xy : Fin 2 → F×F)
    {pub : Witness C.publicWords} (old : Witness C.numWords) (pu : C.toInstance.PublicHolds pub old)
    (prior : r.Installed xy old) (words : checkWords C.numWords C.publicWords C.groups.toList) :
    ∃ W, C.toInstance.PublicHolds pub W ∧ r.Installed xy W ∧ b.Installed xy W ∧
      ∀ h∈C.groups.toList, h.wordBase≠b.member.group.wordBase → Preserved old W h := by
  obtain ⟨W,publicOK,rs,ps,keep⟩ := b.installExact xy old pu prior words
  exact ⟨W,publicOK,rs,ps,fun h hm apart i hi => keep h hm i hi (fun _ eqn => apart (congrArg Prod.fst eqn).symm)⟩

def PermutationBatch.ontoOpening? {C s} {r : RoundBatch C s} (b : PermutationBatch r)
    (m : Members C) {hash ports constants} {path : Path.CertifiedPaths C m.groups hash ports constants}
    {prf} {note : GroupMember C} {nd kd cm l ix slots idx}
    (move : OpeningMotion path prf note.group nd kd cm l ix slots idx) :
    Option (PLift (∀ {st t old}, transferRules Orchard.parameters st t →
      OpeningWitness path prf note.group nd kd cm l ix slots idx st t old → r.Installed (nullifierInputs t) old →
      ∃ W, OpeningWitness path prf note.group nd kd cm l ix slots idx st t W ∧
        r.Installed (nullifierInputs t) W ∧ b.Installed (nullifierInputs t) W)) := do
  if ck : checkWords C.numWords C.publicWords C.groups.toList ∧
      (openingGroups path prf note.group).all (fun g => g.wordBase != b.member.group.wordBase)=true then
    return ⟨by
      intro st t old valid opening rounds
      obtain ⟨W,pu,rs,parents,keep⟩ := b.install _ old opening.1.rest.publicBytes rounds ck.1
      exact ⟨W,move valid opening pu (fun h hm => keep h (openingMember m path prf note hm)
        (bne_iff_ne.mp (List.all_eq_true.mp ck.2 h hm))),rs,parents⟩⟩
  else none

end Ironwood.R1CS.Circuit.JoinSplit.PoseidonProof
