module
public import Ironwood.Outer.Oracle
public import Drift.Oracle.Proofs.Allowance
public import Drift.Coding.Proofs.Inherited
import Mathlib.Tactic.Linarith

/-! Entry in two moves. A pin is a public vector of points and answers.
Its candidate set makes sense before there is any incoming linear claim. -/
@[expose] public section
noncomputable section
namespace Ironwood.Outer
open Drift Binary Folding Finset
open scoped Classical

structure Pin (F : Type) (s : Shape) where
  points : Pins F s
  values : Fin s.anchors → F

variable {F I D : Type} [Field F] {s : Shape} [Fintype I]
  (v : View F I s.m s.depth)

def Pin.agrees (p : Pin F s) (t : Table F s.m s.depth) :=
  v.cutoff < (v.support .start t).card ∧ ∀ i, eval (p.points i) t = p.values i

variable [Fintype F]

theorem Pin.unique (p : Pin F s) (good : v.ambiguity s.depth p.points = 0)
    {a b : Table F s.m s.depth} (ha : p.agrees v a) (hb : p.agrees v b) : a = b := by
  apply v.unique_pin _ good (mem_filter.mpr ⟨mem_univ _, ha.1⟩)
    (mem_filter.mpr ⟨mem_univ _, hb.1⟩)
  funext i
  exact (ha.2 i).trans (hb.2 i).symm

/-- Analysis only. No choice is made by the verifier. -/
def Pin.candidate (p : Pin F s) : Option (Table F s.m s.depth) :=
  if h : ∃ t, p.agrees v t then some h.choose else none

theorem Pin.fixed (p : Pin F s) (good : v.ambiguity s.depth p.points = 0)
    {t} (h : p.agrees v t) : p.candidate v = some t := by
  have ex : ∃ u, p.agrees v u := ⟨t,h⟩
  rw [Pin.candidate,dite_eq_left ex,p.unique v good ex.choose_spec h]

variable (O : D → Type) (bad : Pins F s → Prop)

namespace EntryPoint
variable (A : Boundary (Answer F s O))
  (credit : A.Public → Pin F s → Option A.Witness → ℝ)

def marked : Boundary (Answer F s O) where
  Public := A.Public × Pin F s
  Private := Table F s.m s.depth
  Witness := A.Witness
  potential _ z w := if bad z.2.points then 1 else credit z.1 z.2 w

/-- The old statement passes through unchanged. Only the private layout
may change, e.g. a single exit column becomes the next table. -/
def pin (layout : A.Private → Table F s.m s.depth) :
    Reduction A (marked O bad A credit) (Fin s.anchors → F) where
  reduce x y := .query .entry fun p => .done (x,⟨p,y⟩)
  prove _ t := .query .entry fun p => .done ((fun i => eval (p i) (layout t)),layout t)
  extract _ _ _ := some

def entryFee : Key F s D → ℝ
  | .entry => 1 / q F
  | _ => 0

private def loss : Entry (Answer F s O) → ℝ
  | ⟨.entry,p⟩ => if bad p then 1 else 0
  | _ => 0

variable [∀ d, Fintype (O d)] [∀ d, Nonempty (O d)]

theorem pin_sound (layout : A.Private → Table F s.m s.depth)
    (back : Log (Answer F s O) → A.Public → (Fin s.anchors → F) → A.Witness → Option A.Witness)
    (budget : Coding.chance bad ≤ 1 / q F)
    (nn : ∀ l x w, 0 ≤ A.potential l x w)
    (le : ∀ l x (p : Pin F s) w, l.lookup .entry = some p.points → ¬bad p.points →
      credit x p w ≤ A.potential l x (w.bind (back l x p.values))) :
    Accounted { pin O bad A credit layout with extract := back } (Log.weightedCount entryFee) := by
  apply Accounted.ofQuery (loss O bad)
  · rintro ⟨i,a⟩
    cases i <;> simp [loss]
    split <;> simp
  · intro i
    cases i with
    | entry => exact budget
    | _ => simp [loss,entryFee]
  intro l x m y run w
  simp only [pin,Algo.replay] at run
  obtain ⟨p,hp,eq⟩ := Option.bind_eq_some_iff.mp run
  cases eq
  refine ⟨⟨.entry,p⟩, Log.mem_of_lookup hp, ?_⟩
  simp only [marked,loss]
  split
  · exact sub_le_self _ (nn ..)
  · exact sub_nonpos.mpr (le _ _ ⟨p,m⟩ w hp (by assumption))

def creditAt (x : Binary.Sum F s.m s.depth) (p : Pin F s)
    (w : Option (Table F s.m s.depth)) : ℝ :=
  if ∃ t, w = some t ∧ (start (s := s) x p.points p.values).pinned v t then 1 else 0

def ready := marked O bad (.input v.valid (Table F s.m s.depth)) (creditAt v)

def attach : Reduction (ready v O bad) (guarded O v bad s.depth) Unit where
  reduce z _ := .done (start z.1 z.2.points z.2.values)
  prove _ t := .done ((),t)
  extract _ _ _ := some

theorem attach_sound : Accounted (attach v O bad) (fun _ => 0) := by
  apply Accounted.ofNonincrease
  intro l z m y run w
  change some (start (s := s) z.1 z.2.points z.2.values) = some y at run
  cases run
  have back : w.bind ((attach v O bad).extract l z m) = w := by cases w <;> rfl
  rw [back]
  simp only [ready,marked,guarded,pinnedBoundary,creditAt,entry_zero]
  simp only [start]
  split_ifs <;> simp_all
  apply le_of_eq
  congr 1

end EntryPoint
end Ironwood.Outer
