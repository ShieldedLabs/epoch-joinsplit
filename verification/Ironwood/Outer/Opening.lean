module
public import Ironwood.Outer.Batch
public import Ironwood.Outer.Pin
public import Ironwood.Outer.Wire
import Mathlib.LinearAlgebra.Pi

/-! The old position selects a whole tuple or an erasure. Its folded
scalar supplies the right side of one equation on the next table. -/
@[expose] public section
noncomputable section
namespace Ironwood.Outer
open DriftLab Binary Folding
open scoped Classical

/-- Both links and terminal disclosure compare one scalar after the last fold. -/
theorem matches_exit {F I : Type} [Field F] {m b : ℕ} (v : View F I m b)
    (p : Path F b 0) (t : Table F m 0) (i : I) :
    v.matchesAt p t i ↔
      (v.word i).map (fun z => p.apply z Fin.elim0) = some (v.encode (t Fin.elim0) i) := by
  unfold View.matchesAt
  cases v.word i with
  | none => simp
  | some z =>
    simp only [Option.map_some,Option.some.injEq]
    exact ⟨fun h => congrFun h Fin.elim0,fun h => by
      funext u
      rw [Subsingleton.elim u (Fin.elim0 : Bits 0)]
      exact h⟩

structure Link (F I K : Type) [Field F] (a b : Shape) (j : ℕ) where
  old : View F I a.m a.depth
  next : View F K b.m b.depth
  layout : Table F a.m 0 ≃ₗ[F] Table F b.m b.depth
  decode : (I → Option F) → Option (Cube a.m F)
  bad : Pins F b → Prop

namespace Link
variable {F I K : Type} [Field F] {a b : Shape} {j : ℕ}
    (L : Link F I K a b j)

abbrev Attempt := Fin (2^32)
abbrev Sample (I : Type) (j : ℕ) := Fin (2^queryBits) × (Fin j ↪ I)
abbrev Context (F : Type) (a b : Shape) := State F a 0 × Pin F b

structure Opened (F I : Type) (a b : Shape) (j : ℕ) where
  prior : Context F a b
  nonce : Attempt
  sample : Sample I j

abbrev Index (x : State F a 0) (j : ℕ) := Fin a.anchors ⊕ Fin x.count ⊕ Fin j

variable (y : Opened F I a b j)

def leaf (i : Fin j) : Option F :=
  (L.old.word (y.sample.2 i)).map (fun z => y.prior.1.path.apply z Fin.elim0)

def validOpen :=
  y.prior.1.ok ∧ Wire.linear y.prior.1 ∧ y.sample.1 = 0 ∧ ∀ i, (L.leaf y i).isSome

/-- Carry the running equation across the reshape. Add one equation
per anchor, fresh evaluation and authenticated old position. The only
code data required are the public encoder and layout. -/
def batchAt (encode : Cube a.m F →ₗ[F] (I → F))
    (layout : Table F a.m 0 ≃ₗ[F] Table F b.m b.depth)
    (x : State F a 0) (positions : Fin j ↪ I) (values : Fin j → F) :
    Batch F b.m b.depth (Index x j) :=
  let pull (f : Table F a.m 0 →ₗ[F] F) (r : F) : Equation F b.m b.depth :=
    ⟨f.comp layout.symm.toLinearMap,r⟩
  let evaluation (e : Evaluation F a.m 0) := pull (Equation.dot (weight e.point)) e.value
  { running := pull (Equation.dot x.ordinary.linear) x.ordinary.target
    extra := fun
      | .inl i => evaluation (x.anchors i)
      | .inr (.inl i) => evaluation (x.fresh i)
      | .inr (.inr i) => pull ((LinearMap.proj (positions i)).comp
          (encode.comp (LinearMap.proj Fin.elim0))) (values i) }

def batchWith (values : Fin j → F) :=
  batchAt (b := b) L.old.encode L.layout y.prior.1 y.sample.2 values

def batch := L.batchWith y (fun i => (L.leaf y i).getD 0)

variable [Fintype I]

omit [Fintype I] in
theorem leaf_iff (t : Table F a.m 0) (i : Fin j) :
    L.old.matchesAt y.prior.1.path t (y.sample.2 i) ↔
      L.leaf y i = some (L.old.encode (t Fin.elim0) (y.sample.2 i)) := by
  exact matches_exit L.old y.prior.1.path t (y.sample.2 i)

omit [Fintype I] in
theorem batch_iff (t : Table F b.m b.depth) (ok : L.validOpen y) :
    (L.batch y).exact t ↔ Disclosure.passes L.old y.prior.1 (L.layout.symm t) y.sample.2 := by
  obtain ⟨pass,lin,_,present⟩ := ok
  have running : (L.batch y).running.holds t ↔ y.prior.1.ordinary.holds (L.layout.symm t) := by
    unfold Wire.linear at lin
    simp only [Binary.Sum.holds,Binary.Sum.value,lin,Pi.zero_apply,zero_mul,zero_add]
    rfl
  refine ⟨fun h => ⟨⟨pass,running.mp h.1,fun i => h.2 (.inl i),
    fun i => h.2 (.inr (.inl i))⟩,fun i => ?_⟩,?_⟩
  · rw [leaf_iff]
    have eq : L.old.encode (L.layout.symm t Fin.elim0) (y.sample.2 i) =
        (L.leaf y i).getD 0 := h.2 (.inr (.inr i))
    rw [eq]
    specialize present i
    cases e : L.leaf y i <;> simp_all
  · rintro ⟨⟨_,ordinary,anchors,fresh⟩,hit⟩
    refine ⟨running.mpr ordinary,?_⟩
    rintro (i | i | i)
    · exact anchors i
    · exact fresh i
    · change L.old.encode (L.layout.symm t Fin.elim0) (y.sample.2 i) = (L.leaf y i).getD 0
      rw [(L.leaf_iff y _ i).mp (hit i)]
      rfl

/-- Honest openings on a full original word match along every fold path. -/
theorem full (original : Table F a.m a.depth)
    (word : ∀ i, L.old.matchesAt .start original i) (x : State F a 0) (i : I) :
    L.old.matchesAt x.path (x.path.apply original) i := by
  have mem := L.old.support_path x.path original
  exact (Finset.mem_filter.mp (mem (Finset.mem_filter.mpr ⟨Finset.mem_univ i,word i⟩))).2

end Link
end Ironwood.Outer
