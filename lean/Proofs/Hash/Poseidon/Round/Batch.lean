import Proofs.Hash.Poseidon.Round.Writer

namespace Ironwood.R1CS.Circuit.JoinSplit.PoseidonProof
open CompiledWitness Matrix Reduction PackedAdder
set_option maxRecDepth 8192
attribute [local irreducible] RecoveryJoinSplit.Orchard.parameters RecoveryJoinSplit.poseidon
local instance : NeZero RecoveryJoinSplit.baseModulus := ⟨by decide⟩

abbrev RoundIndex := Fin 2 × Fin 64

def roundOrder : List RoundIndex := (List.finRange 2).flatMap fun q => (List.finRange 64).map (q,·)
theorem roundCoverage (j : RoundIndex) : j∈roundOrder :=
  List.mem_flatMap.mpr ⟨j.1,List.mem_finRange _,List.mem_map.mpr ⟨j.2,List.mem_finRange _,rfl⟩⟩

structure RoundBatch (C : ChipCircuit) (s : Schedule) where
  frame : (j : RoundIndex) → RoundWriter C s j.2
  unique : Function.Injective (fun j => ((frame j).site.group.wordBase,(frame j).site.instanceIndex))

def RoundBatch.load? {C : ChipCircuit} (s : Schedule) (rounds : Array RoundSite) (tuned : Bool)
    (fused : Option (FusedWriter C)) : Option (RoundBatch C s) := do
  let mut entries : Array ((j : RoundIndex) × RoundWriter C s j.2) := #[]
  for j in roundOrder do
    let raw ← rounds.find? (fun it => it.side==j.1.val && it.index==j.2)
    let a ← roundWriter? s j.2 raw tuned fused
    entries := entries.push ⟨j,a⟩
  let get (j : RoundIndex) : Option (RoundWriter C s j.2) := do
    let e ← entries[64*j.1.val+j.2.val]?
    if idEq : e.1=j then return idEq ▸ e.2 else none
  if valid : roundOrder.all (fun j => (get j).isSome) then
    let frame := fun j => (get j).get (List.all_eq_true.mp valid j (roundCoverage _))
    let apart ← uniqueAddresses? roundOrder roundCoverage (fun j => ((frame j).site.group.wordBase,(frame j).site.instanceIndex))
    return ⟨frame,apart.down⟩
  else none

/-- Vector at the entrance of each round, after the optional change of basis. -/
def roundInput (s : Schedule) (xy : Fin 2 → F×F) (j : RoundIndex) : V :=
  let v := initial (xy j.1).1 (xy j.1).2
  (s.round j.2).enter *ᵥ optimizedPrefix s v j.2.val j.2.isLt.le

def RoundBatch.Local {C s} (b : RoundBatch C s) (xy : Fin 2 → F×F) (j : RoundIndex) (z : Nat → Bool) : Prop :=
  let r := s.round j.2
  let a := b.frame j
  let v := roundInput s xy j
  RoundValues {a.site.definition with body:=a.site.group.body} (ordinaryArgs r v a.site.sparse)
    (sboxResult r.mix (isFull j.2) v r.add) z ∧
    match a.code with
    | none => True
    | some prog => Matches z prog.finish.regs (run prog.ops (ordinaryArgs r v a.site.sparse))

structure RoundBatch.Installed {C s} (b : RoundBatch C s) (xy : Fin 2 → F×F) (W : Witness C.numWords) : Prop where
  gateValues : ∀ j, let a := (b.frame j).site
    a.group.body.LocalHolds (a.group.pinVal W a.instanceIndex)
  registers : ∀ j, let a := (b.frame j).site
    ∃ pins, b.Local xy j pins ∧ ∀ k≤64*a.group.body.usedWords, a.group.pinVal W a.instanceIndex k=pins k

def RoundBatch.Keep {C s} (b : RoundBatch C s) (old W : Witness C.numWords) :=
  ∀ h∈C.groups.toList, ∀ i<h.invocations, (∀ j, ((b.frame j).site.group.wordBase,(b.frame j).site.instanceIndex)≠(h.wordBase,i)) →
    ∀ k≤64*h.body.usedWords, h.pinVal W i k=h.pinVal old i k

theorem RoundBatch.install {C s} (b : RoundBatch C s) (xy : Fin 2 → F×F) {pub : Witness C.publicWords}
    (old : Witness C.numWords) (publicOld : C.toInstance.PublicHolds pub old)
    (words : checkWords C.numWords C.publicWords C.groups.toList) :
    ∃ W, C.toInstance.PublicHolds pub W ∧ b.Installed xy W ∧ b.Keep old W := by
  have made j : ∃ pins, b.Local xy j pins := (b.frame j).build _
  let v := fun j => (made j).choose
  obtain ⟨W,pu,read,keep⟩ := installBatch old publicOld words roundOrder roundCoverage
    (fun j => (b.frame j).site.group) (fun j => (b.frame j).site.instanceIndex) v
    (fun j => (b.frame j).member) (fun j => (b.frame j).active) b.unique (fun j => (made j).choose_spec.1.unit)
  refine ⟨W,pu,⟨fun j e => ?_,fun j => ⟨v j,(made j).choose_spec,read j⟩⟩,keep⟩
  have checked := (b.frame j).bounds
  simp only [roundBounds,Bool.and_eq_true] at checked
  have eqn := localEq checked.1.1 (read j)
  exact (congrArg₂ Bool.and (eqn .a e) (eqn .b e)).trans (((made j).choose_spec.1.gates e).trans (eqn .c e).symm)

theorem translateReturnBit {d : ChipDef} {z w} (ok : d.output.all (fun v => v.all (fun k => decide (k≤64*d.body.usedWords))))
    (keep : ∀ p≤64*d.body.usedWords, z p=w p) (address : Nat) :
    parity z (d.output[address]?.getD #[]).toList=parity w (d.output[address]?.getD #[]).toList := by
  let pins := (d.output[address]?.getD #[]).toList
  have cap (p) (inPins : p∈pins) : p≤64*d.body.usedWords := by
    cases found : d.output[address]? with
    | none => simp [pins,found] at inPins
    | some xs =>
      have h := Array.all_eq_true.mp ok address (Array.getElem?_eq_some_iff.mp found).choose
      have mem : p∈xs := by simpa only [pins,found,Option.getD_some,Array.mem_toList_iff] using inPins
      obtain ⟨i,hi,eqn⟩ := Array.mem_iff_getElem.mp mem
      have hx : (d.output[address]?)=some xs := found
      obtain ⟨hn,atIdx⟩ := Array.getElem?_eq_some_iff.mp hx
      rw [atIdx] at h
      rw [←eqn]
      exact of_decide_eq_true (Array.all_eq_true.mp h i hi)
  have eqn (xs : List Nat) (covered : ∀ p∈xs,p≤64*d.body.usedWords) : parity z xs=parity w xs := by
    induction xs with
    | nil => rfl
    | cons p ps ih => rw [parity,parity,keep p (covered _ (by simp)),ih (fun k hk => covered k (by simp [hk]))]
  exact eqn pins cap

theorem translateOutput {d : ChipDef} {z w} (ok : d.output.all (fun v => v.all (fun k => decide (k≤64*d.body.usedWords))))
    (keep : ∀ p≤64*d.body.usedWords, z p=w p) (j : Fin 3) : outputWord d z j=outputWord d w j := by
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  simp only [outputWord,decode_bit _ _ hk]
  exact translateReturnBit ok keep _


end Ironwood.R1CS.Circuit.JoinSplit.PoseidonProof
