module
public import Ironwood.Composition.Trials
public import Ironwood.Composition.Layout
public import Ironwood.Online.Knowledge

/-! Choosing an opening after a trial would invalidate a fixed-witness
bound. Every application key therefore names the first stamp and complete
pin, even for a speculative query. Both accounts use the very same table. -/
@[expose] public section
noncomputable section
namespace Ironwood.Composition
open DriftLab Ironwood.Inner Outer Outer.Family Online
open scoped Classical

namespace Adaptive

abbrev Policy := Online.Log → Stamp → EntryPin → Circuit × Layout

def active (h : Online.Log) (a : Stamp) (p : EntryPin) :=
  slice h (.inner a p) ≠ [] ∨ slice h (.bridge a p) ≠ []

/-- The prefix strictly before the first trial, or all of h if still unused. -/
def prior (h : Online.Log) (a : Stamp) (p : EntryPin) : Online.Log :=
  List.reverseRec (motive := fun _ => Online.Log) []
    (fun l e prev => if active (l ++ [e]) a p then prev else l ++ [e]) h

theorem prior_fixed (h : Online.Log) {i j : Context} {k : Input i} (x : Reply i k)
    (used : i = j ∨ slice h j ≠ []) (a : Stamp) (p : EntryPin)
    (kind : j = .inner a p ∨ j = .bridge a p) :
    prior (h ++ [⟨⟨i,k⟩,x⟩]) a p = prior h a p := by
  have ne : slice (h ++ [⟨⟨i,k⟩,x⟩]) j ≠ [] := by
    by_cases eq : i = j
    · subst j; simp [same]
    · rw [other h x eq]; exact used.resolve_left eq
  have hit : active (h ++ [⟨⟨i,k⟩,x⟩]) a p := by
    rcases kind with rfl | rfl
    · exact Or.inl ne
    · exact Or.inr ne
  simp [prior,hit]


def selectAt (f : Policy) (h : Online.Log) (a : Stamp) (p : EntryPin) :=
  f (prior h a p) a p

end Adaptive
open Adaptive

variable (f : Policy) (s : Setup) (I : Circuit) (L : Layout) (l : Online.Log)

/-- The default prices speculative branches with no candidate.
A successful extraction proves that the option was populated. -/
def candidate (a : Stamp) (p : EntryPin) : Word :=
  (p.candidate (RS.entryView (one l a) s.first)).getD 0

def charge : (i : Context) → DriftLab.Log (Reply i) → ℝ
  | .inner .. => DriftLab.Log.weightedCount rate
  | .bridge .. => DriftLab.Log.weightedCount price
  | _ => fun _ => 0

def localAt : (i : Context) → Allowance (charge i)
  | .inner a p =>
    let (I,L) := selectAt f l a p
    let w := L.opening I (candidate s l a p)
    innerAccount I w.words w.pads
  | .bridge a p =>
    let (I,L) := selectAt f l a p
    (bridgeLoss (L.opening I (candidate s l a p))).account
  | .raw => unused
  | .first .. => unused
  | .second .. => unused
  | .third .. => unused
  | .terminal .. => unused

theorem stable {i j : Context} {k : Input i} (x : Reply i k)
    (active : i = j ∨ slice l j ≠ []) (a : Stamp) (p : EntryPin) (mem : a.root ∈ j.roots) :
    candidate s (l ++ [⟨⟨i,k⟩,x⟩]) a p = candidate s l a p := by
  unfold candidate one Online.root
  rw [frozen l x active mem]

def book : Book charge where
  localAt := localAt f s
  stable := by
    intro h i k x j active
    cases j with
    | inner a p | bridge a p =>
      simp only [localAt, selectAt, prior_fixed h x active a p (by simp),
        stable s h x active a p (by simp [Context.roots])]
      rfl
    | _ => rfl

variable {s}

def Adaptive.account (ok : Valid s) := (Online.account ok).add (book f s).combined

abbrev account (ok : Valid s) := Adaptive.account (fun _ _ _ => (I,L)) ok

def bound := Online.bound l + Book.total charge l

theorem costs :
    Book.total Online.charge l + exposure l + Book.total charge l = bound l := by
  rw [Online.accounting]; rfl

theorem empty : Book.total charge [] = 0 := by
  have h (i : Context) : charge i (slice [] i) = 0 := by
    cases i <;> rfl
  simp [Book.total,h]

end Ironwood.Composition
