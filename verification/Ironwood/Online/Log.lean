module
public import Ironwood.Outer.Family
public import Ironwood.Composition.Requests
public import Ironwood.Outer.Profile
public import Ironwood.Commitment.Opening
public import Mathlib.Tactic.DeriveFintype

/-! Stages name their current and preceding roots. The inner proof and
bridge also name the entry pin. Only the analysis reads the compression log.
A speculative query to a later stage freezes its ancestors too. -/
@[expose] public section
noncomputable section
namespace Ironwood.Online
open DriftLab Outer Outer.Family Inner Commitment
open FiatShamir.Blake3 (Digest)
open scoped Classical

structure Stamp where
  /-- The typed oracle binds the entire public statement before sampling.
  This requires no injectivity assumption on a fixed-width digest. -/
  statement : Fin 200 → Fin 256
  state : Digest
  root : Digest
  deriving Fintype

abbrev EntryPin := Pin GF128 First.shape

instance : Fintype EntryPin :=
  Fintype.ofEquiv (Pins GF128 First.shape × (Fin First.shape.anchors → GF128))
    ⟨fun (p,y) => ⟨p,y⟩,fun e => (e.points,e.values),fun _ => rfl,fun _ => rfl⟩

inductive Context where
  | raw
  | inner (a : Stamp) (p : EntryPin)
  | bridge (a : Stamp) (p : EntryPin)
  | first (a : Stamp)
  | second (a b : Stamp)
  | third (a b c : Stamp)
  | terminal (a b c : Stamp)
  deriving Fintype

def Context.roots : Context → Finset Digest
  | .raw => ∅
  | .inner a _ | .bridge a _ | .first a => {a.root}
  | .second a b => {a.root,b.root}
  | .third a b c | .terminal a b c => {a.root,b.root,c.root}

abbrev Input : Context → Type
  | .raw => Commitment.Key
  | .inner .. => Composition.Masked
  | .bridge .. => Composition.Key
  | .first _ => Outer.Key GF128 First.schedule.shape Empty
  | .second .. => Link.Keys GF128 First.schedule.Position Empty First.schedule.shape Second.schedule.shape First.schedule.queries
  | .third .. => Link.Keys GF128 Second.schedule.Position Empty Second.schedule.shape Third.shape Second.schedule.queries
  | .terminal .. => Terminal.Request GF128 ⊕ Empty

abbrev Reply : (c : Context) → Input c → Type
  | .raw => FiatShamir.Blake3.Answer
  | .inner .. => Composition.Draw
  | .bridge .. => Composition.Answer
  | .first _ => Routes.A GF128 First.schedule
  | .second .. => Routes.B GF128 First.schedule Second.schedule
  | .third .. => Routes.C GF128 Second.schedule
  | .terminal .. => Join (Routes.T GF128) Routes.Closed

-- Fix the same equality procedure as Terminal.sound once, before
-- transporting terminal lookups through the online family.
set_option synthInstance.maxSize 2048 in
instance terminalDec : DecidableEq (Terminal.Request GF128 ⊕ Empty) := by infer_instance

instance dec (c : Context) : DecidableEq (Input c) := by
  cases c <;> simp only [Input] <;> infer_instance

instance finite (c : Context) (k : Input c) : Fintype (Reply c k) := by
  cases c <;> simp only [Reply] <;> infer_instance

instance inhabited (c : Context) (k : Input c) : Nonempty (Reply c k) := by
  cases c <;> simp only [Reply] <;> infer_instance

abbrev Oracle := Family.Oracle Reply
abbrev Log := DriftLab.Log Oracle

abbrev raw (l : Log) : Commitment.History := slice l .raw

def exposed (l : Log) : Finset Digest :=
  (l.map fun e => e.input.1).toFinset.biUnion Context.roots

variable (l : Log) {b : Context} {k : Input b} (a : Reply b k)

theorem exposed_append :
    exposed (l ++ [⟨⟨b,k⟩,a⟩]) = b.roots ∪ exposed l := by
  ext d
  simp [exposed]

theorem exposed_of_slice {c : Context} (h : slice l c ≠ []) : c.roots ⊆ exposed l := by
  induction l using List.reverseRecOn with
  | nil => exact (h rfl).elim
  | append_singleton l e ih =>
    obtain ⟨⟨i,j⟩,x⟩ := e
    rw [exposed_append]
    by_cases eq : i = c
    · subst i; exact Finset.subset_union_left
    · rw [other l x eq] at h
      exact (ih h).trans Finset.subset_union_right

/-- Keep the raw prefix strictly before the first ideal query naming d.
    Prior to that query the prefix grows with the raw log. -/
def before (l : Log) (d : Digest) : Commitment.History :=
  List.reverseRec (motive := fun _ => Commitment.History) []
    (fun h e prev => if d ∈ exposed h then prev else raw (h ++ [e])) l

theorem before_append (e : Entry Oracle) (d : Digest) :
    before (l ++ [e]) d = if d ∈ exposed l then before l d else raw (l ++ [e]) := by
  simp [before]

theorem unseen {d : Digest} (h : d ∉ exposed l) : before l d = raw l := by
  cases l using List.reverseRecOn with
  | nil => simp [before,raw,slice]
  | append_singleton l e =>
    obtain ⟨⟨i,j⟩,x⟩ := e
    rw [exposed_append,Finset.mem_union,not_or] at h
    rw [before_append,ite_eq_right h.2]

theorem frozen {c : Context} (active : b = c ∨ slice l c ≠ [])
    {d : Digest} (mem : d ∈ c.roots) :
    before (l ++ [⟨⟨b,k⟩,a⟩]) d = before l d := by
  rw [before_append]
  split
  · rfl
  · rename_i fresh
    rcases active with rfl | old
    · have ne : b ≠ .raw := by rintro rfl; simp [Context.roots] at mem
      rw [unseen l fresh]
      exact other l a ne
    · exact (fresh (exposed_of_slice l old mem)).elim

def root (l : Log) (s : Stamp) : Root := ⟨before l s.root,s.root⟩

abbrev one (l : Log) (s : Stamp) : First.schedule.Word GF128 :=
  (root l s).word LaneCodec.first First.logN
abbrev two (l : Log) (s : Stamp) : Second.schedule.Word GF128 :=
  (root l s).word LaneCodec.second Second.logN
abbrev three (l : Log) (s : Stamp) : Third.schedule.Word GF128 :=
  (root l s).word LaneCodec.third Third.logN

end Ironwood.Online
