module
public import Ironwood.Outer.Distance
public import Ironwood.Outer.LinkSound
public import Ironwood.Outer.LinkHonest
public import Ironwood.Outer.Certified
import Mathlib.Logic.Equiv.Fin.Basic

/-! A stage fixes a received word, a linear encoder and a certified
error-and-erasure decoder. Only soundness needs the list certificate.
Links decode the old word on the support of the newly recovered column. -/
@[expose] public section
noncomputable section
namespace Ironwood.Outer
open DriftLab Binary Folding EntryPoint
open scoped Classical

namespace Link

/-- The next folds consume the first n remaining coordinates. No padding,
additional encoding slots or new witness values enter this reindexing. -/
def splitColumn (F : Type) [Field F] (n m : ℕ) :
    Table F (n+m) 0 ≃ₗ[F] Table F m n where
  toFun h i k := h Fin.elim0 (Fin.append i k)
  invFun t _ p := t (fun i => p (Fin.castAdd m i)) (fun k => p (Fin.natAdd n k))
  left_inv h := by
    funext i p
    rw [Subsingleton.elim i (Fin.elim0 : Bits 0)]
    simp [Fin.append_castAdd_natAdd]
  right_inv t := by funext i k; simp
  map_add' _ _ := rfl
  map_smul' _ _ := rfl


variable {F D : Type} [Field F] [Fintype F]
variable {I K : Type} [Fintype I] [Fintype K] {a b : Shape} {j : ℕ}
    (O : D → Type) (L : Link F I K a b j)

/-- From the old exit through all successor folds. Entry is already paid
by the link, so only the successor rounds are appended. -/
def through := (L.reduce O).compose (rounds (Result O) L.next L.bad b.depth)

def rate (k : Keys F I D a b j) :=
  entryFee k + (sampleRate k + mixRate k) + foldFee b.depth k

omit [Field F] [Fintype I] in
theorem rate_eq (k : Keys F I D a b j) :
    rate k = match k with
      | .outside (.other _) => 0
      | _ => 1 / q F := by
  have eq : rate k = price k + (sampleRate k + mixRate k) := by
    unfold rate price
    ac_rfl
  rw [eq,price_eq]
  cases k with
  | outside d => cases d <;> simp [sampleRate,mixRate]
  | _ => simp [sampleRate,mixRate]

variable [Nonempty (Fin j ↪ I)] [∀ d, Fintype (O d)] [∀ d, Nonempty (O d)]

theorem through_sound (cert : L.Valid) (budget : Budget b L.next) (eq : budget.bad = L.bad) :
    Accounted (L.through O) (Log.weightedCount rate) := by
  have tail := rounds_sound (Result (I := I) (a := a) (b := b) (F := F) (j := j) O)
    L.next budget b.depth
  rw [eq] at tail
  exact (L.sound O cert).composeRates tail

end Link

structure Block (s : Schedule) (F : Type) [Field F] where
  encode : s.Encoder F
  word : s.Word F
  decode : (s.Position → Option F) → Option (s.Column F)
  correct : Corrects (s := s.shape) (s.view encode word) decode (s.cutoff + 1)

namespace Block
variable {s u : Schedule} {F D : Type} [Field F] [Fintype F]
  (x : Block s F) (y : Block u F)

abbrev view := s.view x.encode x.word
abbrev Bounds := s.CodeBounds x.encode

abbrev Layout (s u : Schedule) (F : Type) [Field F] :=
  Table F s.shape.m 0 ≃ₗ[F] Table F u.shape.m u.shape.depth

def link (layout : Layout s u F) : Link F s.Position u.Position s.shape u.shape s.queries where
  old := x.view
  next := y.view
  bad := u.ambiguous y.encode y.word
  layout := layout
  decode := x.decode

variable (O : D → Type) [∀ i, Fintype (O i)] [∀ i, Nonempty (O i)]

theorem through_sound [Nonempty (Fin s.queries ↪ s.Position)] (layout : Layout s u F)
    (card : Fintype.card F = Schedule.Q) (cert : u.Valid) (bounds : y.Bounds)
    (sample : Disclosure.Price s.positions s.cutoff s.width s.queries Schedule.Q) :
    Accounted ((x.link y layout).through O) (Log.weightedCount Link.rate) := by
  let budget := Schedule.budget y.encode y.word cert card bounds
  apply Link.through_sound O _ _ budget rfl
  refine ⟨budget.entry,fun _ good => u.unambiguous _ _ cert good,x.correct,?_⟩
  change Disclosure.Price (Fintype.card s.Position) s.cutoff s.width s.queries (q F)
  unfold q
  rw [card,Fintype.card_fin]
  exact sample

end Block
end Ironwood.Outer
