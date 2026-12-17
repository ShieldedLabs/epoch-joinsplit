import Boundary.Compression.FieldGroup

/-! Exchange the selected set of a tape with the image of an independent
uniform injection. The permutation acts on every tape cell, preserving
all equalities, duplicate positions and the stopping point. A short tape
is left unchanged. No sampling from a conditional distribution is needed. -/
noncomputable section
namespace Ironwood.Boundary.PositionSwap
open DriftLab Finset Ironwood.Verifier.Positions
open scoped Classical
set_option maxHeartbeats 600000

variable {I : Type} [DecidableEq I] {k m : ℕ}

def rotate (σ : Equiv.Perm I) (t : Fin m → I) := σ ∘ t

theorem selected (σ : Equiv.Perm I) (t : Fin m → I) :
    select k (rotate σ t) = (select k t).map σ.toEmbedding := by
  simpa [select,rotate] using
    (Ironwood.Verifier.Positions.rename (k := k) σ.toEmbedding ∅ (List.ofFn t))

theorem duration (σ : Equiv.Perm I) (s : Finset I) (xs : List I) :
    consumed k (s.map σ.toEmbedding) (xs.map σ) = consumed k s xs := by
  induction xs generalizing s with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons,consumed,card_map]
    split
    · simpa only [Finset.map_insert,Equiv.toEmbedding_apply] using congrArg (1 + ·) (ih (insert x s))
    · rfl

variable [Nonempty (Fin k ↪ I)]

def base (k : ℕ) [Nonempty (Fin k ↪ I)] : Finset I :=
  univ.map (Classical.arbitrary (Fin k ↪ I))

def normalize (k : ℕ) [Nonempty (Fin k ↪ I)] (s : Finset I) : Equiv.Perm I :=
  if h : s.card = k then
    (Equiv.Perm.exists_map_finset_eq s (base k) (by simp [base,h])).choose
  else Equiv.refl _

omit [DecidableEq I] in
theorem normal {s : Finset I} (h : s.card = k) :
    s.map (normalize k s).toEmbedding = base k := by
  rw [normalize,dite_eq_left h]
  exact (Equiv.Perm.exists_map_finset_eq s (base k) (by simp [base,h])).choose_spec

def transport (k : ℕ) [Nonempty (Fin k ↪ I)] (s t : Finset I) :=
  (normalize k s).trans (normalize k t).symm

omit [DecidableEq I] in
theorem moves {s t : Finset I} (a : s.card = k) (b : t.card = k) :
    s.map (transport k s t).toEmbedding = t := by
  change s.map ((normalize k s).toEmbedding.trans (normalize k t).symm.toEmbedding) = _
  rw [← map_map,normal a,← normal b,map_map]
  exact congrArg (fun j : I ↪ I => t.map j) (show
    (normalize k t).toEmbedding.trans (normalize k t).symm.toEmbedding =
      Function.Embedding.refl I by ext; simp) |>.trans (by simp)

def swap (p : (Fin k ↪ I) × (Fin m → I)) :=
  let s := select k p.2
  let t := univ.map p.1
  if s.card = k then
    (p.1.trans (transport k t s).toEmbedding,rotate (transport k s t) p.2)
  else p

theorem twice : Function.Involutive (swap (I := I) (k := k) (m := m)) := by
  rintro ⟨e,x⟩
  have ht : (univ.map e).card = k := by simp
  by_cases hs : (select k x).card = k
  · simp only [swap,hs,ite_true,selected,← map_map,moves hs ht,moves ht hs,ht]
    apply Prod.ext
    · ext; simp [transport]
    · funext i; simp [rotate,transport]
  · simp [swap,hs]

theorem coupling (e : Fin k ↪ I) (x : Fin m → I) :
    let y := (swap (e,x)).2
    outcome k y = (if (select k x).card = k then some (univ.map e) else none) ∧
    consumed k ∅ (List.ofFn y) = consumed k ∅ (List.ofFn x) ∧
    ∀ i j, y i = y j ↔ x i = x j := by
  have ht : (univ.map e).card = k := by simp
  by_cases hs : (select k x).card = k
  · simp only [swap,hs,ite_true,outcome,selected,moves hs ht,ht,true_and]
    refine ⟨?_,fun i j => (Equiv.apply_eq_iff_eq ..)⟩
    simpa [rotate] using duration (k := k) (transport k (select k x) (univ.map e)) ∅ (List.ofFn x)
  · simp [swap,hs,outcome]

theorem uniform [Fintype I] :
    Uniform (fun p : (Fin k ↪ I) × (Fin m → I) => (swap p).2) :=
  Uniform.snd.comp (Uniform.equiv (Function.Involutive.toPerm swap twice))

end Ironwood.Boundary.PositionSwap
