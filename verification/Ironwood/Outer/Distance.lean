module
public import examples.Proofs.Decoder

/-! A decoder contract only constrains correctable inputs. The ideal
extractor must never rely on a particular decoder's answer outside that
radius. Restrict successes to the part of the contract all decoders share. -/

@[expose] public section
noncomputable section
namespace Ironwood.Outer.Distance
open DriftLab Binary Folding Finset
open scoped Classical

variable {F I : Type} [Field F] [Fintype I] {s : Shape}
  (v : View F I s.m s.depth) (d : ℕ)

def within (y : I → Option F) (t : Cube s.m F) : Prop :=
  let S := univ.filter fun i => (y i).isSome
  ∃ G ⊆ S, (∀ i ∈ G, y i = some (v.encode t i)) ∧ d + 2 * (S.card - G.card) ≤ S.card

variable {read : (I → Option F) → Option (Cube s.m F)}

theorem forced (ok : Corrects (s := s) v read d) {y t} (near : within (s := s) v d y t) :
    read y = some t := by
  obtain ⟨G,sub,agree,dist⟩ := near
  have found := ok t y _ G sub (fun i hi => (mem_filter.mp hi).2) agree dist
  have eq : (fun i => if i ∈ univ.filter (fun i => (y i).isSome) then y i else none) = y := by
    funext i
    cases hi : y i <;> simp [hi]
  rw [eq] at found
  exact found

def restrict (read : (I → Option F) → Option (Cube s.m F)) (y : I → Option F) :=
  (read y).bind fun t => if within (s := s) v d y t then some t else none

theorem correct (ok : Corrects (s := s) v read d) :
    Corrects (s := s) v (restrict (s := s) v d read) d := by
  intro t w S G sub present agree dist
  unfold restrict
  rw [ok t w S G sub present agree dist,Option.bind_some]
  apply ite_eq_left
  have eq : univ.filter (fun i => (if i ∈ S then w i else none).isSome) = S := by
    ext i
    by_cases hi : i ∈ S <;> simp [hi,present]
  unfold within
  rw [eq]
  exact ⟨G,sub,fun i hi => (ite_eq_left (sub hi)).trans (agree i hi),dist⟩

theorem replace (ok : Corrects (s := s) v read d) {source y t}
    (hit : restrict (s := s) v d source y = some t) : read y = some t := by
  obtain ⟨x,_,h⟩ := Option.bind_eq_some_iff.mp hit
  split at h
  · cases h
    exact forced (s := s) v d ok (by assumption)
  · contradiction

/-- A successful ideal disclosure can be implemented by decoding the
punctured columns. The credit, pin check and exit test can all be erased. -/
theorem columns (ok : Corrects (s := s) v read d) {source x h t}
    (hit : recover v (restrict (s := s) v d source) x h = some t) :
    v.recover read (State.path (s := s) x) h = some t := by
  obtain ⟨word,found,check⟩ := Option.bind_eq_some_iff.mp hit
  split at check
  · cases check
    unfold View.recover at found ⊢
    dsimp only at found ⊢
    split at found
    · rename_i complete
      cases found
      have same (j : Bits s.depth) := replace (s := s) v d ok
        (Option.some_get (complete j)).symm
      split
      · apply congrArg some
        funext j
        exact Option.some.inj ((Option.some_get _).trans (same j))
      · rename_i fail
        exact (fail fun j => Option.isSome_of_eq_some (same j)).elim
    · contradiction
  · contradiction

end Ironwood.Outer.Distance
