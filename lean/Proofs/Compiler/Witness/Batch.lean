import Proofs.Compiler.Witness.Assembly

namespace Ironwood.R1CS.CompiledWitness

/-- Update a finite set of frame invocations in the packed witness. The
index can distinguish arbitrary caller and child roles. Each physical address
gets exactly one writer, and other invocations retain all their used pins. -/
theorem installBatch {C : ChipCircuit} {pub : Witness C.publicWords} (old : Witness C.numWords)
    (publicOld : C.toInstance.PublicHolds pub old)
    (words : checkWords C.numWords C.publicWords C.groups.toList)
    {ι : Type} (indices : List ι) (covers : ∀ j, j∈indices)
    (group : ι → ChipGroup) (inv : ι → Nat) (values : ι → Nat → Bool)
    (member : ∀ j, group j ∈ C.groups.toList) (active : ∀ j, inv j < (group j).invocations)
    (unique : Function.Injective (fun j => ((group j).wordBase, inv j))) (unit : ∀ j, values j 0=true) :
    ∃ W : Witness C.numWords, C.toInstance.PublicHolds pub W ∧
      (∀ j p, p≤64*(group j).body.usedWords → (group j).pinVal W (inv j) p=values j p) ∧
      ∀ g∈C.groups.toList, ∀ i<g.invocations, (∀ j, ((group j).wordBase,inv j) ≠ (g.wordBase,i)) →
        ∀ p≤64*g.body.usedWords, g.pinVal W i p=g.pinVal old i p := by
  let key := fun j => ((group j).wordBase, inv j)
  let lookup := fun k => indices.find? (fun j => decide (key j=k))
  let v : Values := fun g i => match lookup (g.wordBase,i) with
    | some j => values j
    | none => g.pinVal old i
  have found (j : ι) : lookup (key j)=some j := by
    cases h : lookup (key j) with
    | none => exact False.elim ((List.find?_eq_none.mp h j (covers j)) (by simp))
    | some k =>
      have eqn : key k=key j := of_decide_eq_true (List.find?_some (p := fun t => decide (key t=key j)) h)
      rw [unique eqn]
  have pos : 0<C.publicWords := publicOld.1
  have pu : pub.bit 0 0=true := by
    have eqn := publicOld.2.2.2 ⟨0,pos⟩
    have hw : 0<C.numWords := Nat.lt_of_lt_of_le pos (cursorBound words)
    change (if h : 0<C.numWords then old ⟨0,h⟩ else 0#64) = pub ⟨0,pos⟩ at eqn
    rw [dite_eq_left hw] at eqn
    have hu : old.bit 0 0=true := publicOld.2.2.1
    simpa [Witness.bit,pos,hw,←eqn] using hu
  have one (g : ChipGroup) (i : Nat) : v g i 0=true := by
    cases h : lookup (g.wordBase,i) with
    | some j => simpa only [v,h] using unit j
    | none => simpa only [v,h] using (show g.pinVal old i 0=true from publicOld.2.2.1)
  refine ⟨assemble C pub v,publicHolds pub v pos (cursorBound words) pu,?_,?_⟩
  · intro j p bound
    rw [pin words pu pos (member j) (active j) bound (one ..)]
    change (match lookup (key j) with | some k => values k | none => _) p=values j p
    rw [found]
  · intro g mem i hi missed p bound
    have absent : lookup (g.wordBase,i)=none := List.find?_eq_none.mpr fun j _ => by simp [key,missed j]
    rw [pin words pu pos mem hi bound (one ..)]
    simp only [v,absent]

end Ironwood.R1CS.CompiledWitness
