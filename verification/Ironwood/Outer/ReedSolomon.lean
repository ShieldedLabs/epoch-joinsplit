module
public import Ironwood.Outer.Execution
public import Ironwood.Outer.Extract
public import Drift.Coding.ListBounds
public import Mathlib.RingTheory.Polynomial.Basic

/-! Ordinary Reed–Solomon over any distinct positions, in any polynomial
basis. Only the two initial schedules and their Johnson certificates are
specific to this profile. All stages share one polynomial decoder. -/
@[expose] public section
noncomputable section
namespace Ironwood.Outer.RS
open DriftLab Binary Folding Polynomial Finset
open scoped Classical

/-- A linear basis identification also specifies how to return from the
interpolated polynomial to the input coordinates. -/
structure Code (s : Schedule) (F : Type) [Field F] where
  points : s.Position ↪ F
  basis : s.Column F ≃ₗ[F] degreeLT F (2^s.shape.m)

namespace Code
variable {s : Schedule} {F : Type} [Field F] (c : Code s F)

/-- Default coefficient order. Optimized additive bases can supply their
own equivalence without changing the decoder or folding proof. -/
def coefficients (points : s.Position ↪ F) : Code s F where
  points := points
  basis := (LinearEquiv.piCongrLeft F (fun _ => F) (Ironwood.Coding.index s.shape.m)).trans
    (degreeLTEquiv F _).symm

def encode : s.Encoder F :=
  LinearMap.pi fun i => (leval (c.points i)).comp
    ((degreeLT F (2^s.shape.m)).subtype.comp c.basis.toLinearMap)

theorem degree (x : s.Column F) : (c.basis x).val.natDegree < 2^s.shape.m := by
  by_cases h : (c.basis x).val = 0
  · rw [h,natDegree_zero]
    exact pow_pos (by decide) _
  exact (natDegree_lt_iff_degree_lt h).mpr (mem_degreeLT.mp (c.basis x).property)

theorem unique (S : Finset s.Position) (size : 2^s.shape.m ≤ S.card) (x y : s.Column F)
    (eq : ∀ i ∈ S, c.encode x i = c.encode y i) : x = y := by
  apply c.basis.injective
  apply Subtype.ext
  apply eq_of_natDegree_lt_card_of_eval_eq _ _
    (c.points.injective.comp (Subtype.val_injective (p := (· ∈ S))))
  · exact fun i => eq i i.property
  · rw [Fintype.card_coe]
    exact (max_lt (c.degree x) (c.degree y)).trans_le size

def restore (p : F[X]) : s.Column F :=
  if h : p ∈ degreeLT F (2^s.shape.m) then c.basis.symm ⟨p,h⟩ else 0

def read : Scalar s F := Coding.Decode.column c.points (fun _ => 1) (2^s.shape.m) c.restore

theorem correct (size : 2^s.shape.m ≤ s.cutoff + 1) :
    Coding.Decode.Correct c.encode c.read (s.cutoff+1) := by
  apply Coding.Decode.column_correct c.points.injective size
  intro t
  refine ⟨(c.basis t).val,c.degree t,?_,fun i => (one_mul _).trans rfl⟩
  rw [restore,dite_eq_left (c.basis t).property]
  exact c.basis.symm_apply_apply t

def component (word : s.Word F) (size : 2^s.shape.m ≤ s.cutoff + 1) : Block s F :=
  ⟨c.encode,word,Coding.Decode.single c.read,
    Coding.Decode.disclosure (s := s.shape) (s.view c.encode word) c.read (c.correct size)⟩

/-- All three stages use the same reduction to a set-counting problem.
Two distinct candidate columns cannot share a full dimension of hits. -/
theorem bounds [Fintype F] (dim : 2^s.shape.m ≤ s.cutoff + 1)
    (bound : Drift.Coding.ListBound s.Position (2^s.shape.m) (s.cutoff + 1) s.scalar) :
    s.CodeBounds c.encode := by
  refine ⟨?_,fun S h => c.unique S (dim.trans h)⟩
  intro word
  let hits (x : s.Column F) := univ.filter fun i => c.encode x i = word i
  apply bound _ hits (fun _ h => (mem_filter.mp h).2)
  intro x _ y _ ne
  apply lt_of_not_ge
  intro large
  apply ne (c.unique _ large x y ?_)
  intro i hi
  let : DecidableEq s.Position := Classical.typeDecidableEq _
  obtain ⟨l,r⟩ := mem_inter.mp hi
  exact (mem_filter.mp l).2.trans (mem_filter.mp r).2.symm

end Code

/-- Keep the same entry and fold argument for both early stages. -/
def initial : Schedule where
  shape := { m := 16, depth := 4, anchors := 2, fresh := fun _ => 4, workBits := 12 }
  logN := 20
  queries := 56
  cutoff := 268406
  width := 197
  pathBits := 7

def middle : Schedule where
  shape := { m := 12, depth := 4, anchors := 2, fresh := fun _ => 4, workBits := 12 }
  logN := 18
  queries := 38
  cutoff := 33642
  width := 64
  pathBits := 9

theorem initial_valid : initial.Valid := by constructor <;> decide +kernel
theorem middle_valid : middle.Valid := by constructor <;> decide +kernel

theorem initial_price : Disclosure.Price initial.positions initial.cutoff initial.width
    initial.queries Schedule.Q :=
  Disclosure.certify (by decide) (by decide) [268734,268799] (by decide +kernel)

theorem middle_price : Disclosure.Price middle.positions middle.cutoff middle.width
    middle.queries Schedule.Q :=
  Disclosure.certify (by decide) (by decide) [33769] (by decide +kernel)

instance : Nonempty (Fin initial.queries ↪ initial.Position) := ⟨Fin.castLEEmb (by decide)⟩
instance : Nonempty (Fin middle.queries ↪ middle.Position) := ⟨Fin.castLEEmb (by decide)⟩

variable {F D : Type} [Field F] (a : Code initial F) (b : Code middle F)
    (z : Code Third.schedule F) (x : initial.Word F) (y : middle.Word F) (w : Third.schedule.Word F)

def chain : Chain initial middle F :=
  ⟨a.component x (by decide), b.component y (by decide), z.component w (by decide),
    Link.splitColumn F 4 12, Link.splitColumn F 5 7⟩

def readers : Chain.Readers initial middle F := ⟨a.read,b.read,z.read⟩

theorem implements : (chain a b z x y w).Implements (readers a b z) :=
  ⟨Block.direct _ _ rfl,Block.direct _ _ rfl,Block.direct _ _ rfl⟩

variable [Fintype F]

set_option exponentiation.threshold 1428 in
/-- At 134 hits, use disjoint 128-subsets instead of the Johnson bound. -/
theorem final_bounds : Third.schedule.CodeBounds z.encode := by
  refine z.bounds (by decide) (Drift.Coding.ListBound.packing (by decide) ?_)
  simp only [Fintype.card_fin]
  rw [Nat.choose_eq_descFactorial_div_factorial,Nat.choose_eq_descFactorial_div_factorial]
  decide +kernel

theorem valid : (chain a b z x y w).Valid := by
  refine ⟨initial_valid,middle_valid,initial_price,middle_price,
    a.bounds (by decide) ?_,b.bounds (by decide) ?_,final_bounds z⟩
  all_goals
    refine Drift.Coding.ListBound.johnson (by decide) ?_ ?_ ?_
    all_goals simp only [Fintype.card_fin]; decide +kernel

set_option synthInstance.maxSize 2048 in
/-- No list, setup goodness or ideal decoder premise. The three partial
words are fixed before oracle access. The input claim can be adaptive. -/
theorem knowledge (O : D → Type) [∀ i, Fintype (O i)] [∀ i, Nonempty (O i)]
    (card : Fintype.card F = 2^128) :
    let c := chain a b z x y w
    KnowledgeSound c.start.view.valid (c.protocol O).verify (c.extract (readers a b z) O)
      (fun l => (Routes.attempts O F initial middle l : ℝ) / 2^128) :=
  Chain.extraction _ _ O card (valid a b z x y w) (implements a b z x y w)

end Ironwood.Outer.RS
