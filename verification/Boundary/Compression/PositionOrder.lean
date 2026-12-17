import Boundary.Compression.PositionOffer

/-! The wire is sorted. The ideal injection can be in any order.
Relabel the slots of the sparse tree and the link weights by the same
permutation. This preserves the actual sequence of tree hash queries. -/
noncomputable section
namespace Ironwood.Boundary.PositionSwap
open DriftLab Ironwood.Commitment Projection Outer Binary Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 4000

variable {I : Type} [LinearOrder I] {k : ℕ} (e : Fin k ↪ I)

def sorted : Fin k ↪ I := ((univ.map e).orderEmbOfFin (by simp : (univ.map e).card = k)).toEmbedding

theorem wire_order :
    (List.finRange k).map (sorted e) = (univ.map e).sort (· ≤ ·) :=
  listMap_orderEmbOfFin_finRange _ _

def onto : Fin k ≃ ↥(univ.map e) :=
  Equiv.ofBijective (fun i => ⟨e i,mem_map.mpr ⟨i,mem_univ _,rfl⟩⟩)
    ⟨fun _ _ h => e.injective (congrArg Subtype.val h),by
      rintro ⟨x,hx⟩
      obtain ⟨i,_,rfl⟩ := mem_map.mp hx
      exact ⟨i,rfl⟩⟩

def slot : Equiv.Perm (Fin k) :=
  (onto e).trans ((univ.map e).orderIsoOfFin (by simp)).toEquiv.symm

theorem at_slot (j : Fin k) : sorted e (slot e j) = e j := by
  let f := ((univ.map e).orderIsoOfFin (by simp : (univ.map e).card = k)).toEquiv
  exact congrArg Subtype.val (f.apply_symm_apply (onto e j))

theorem reindex {M : Type} [AddCommMonoid M] {A : Type} (f : I → A → M) (v : Fin k → A) :
    ∑ j, f (e j) (v (slot e j)) = ∑ i, f (sorted e i) (v i) := by
  simpa only [at_slot] using Equiv.sum_comp (slot e) (fun i => f (sorted e i) (v i))

theorem values {F : Type} [Fintype F] :
    Uniform (fun v : Fin k → F => v ∘ slot e) :=
  Uniform.equiv (Equiv.arrowCongr (slot e).symm (Equiv.refl _))

omit [LinearOrder I] in
private theorem relabel {J A : Type} {n : ℕ} (p : Equiv.Perm J) (f : J → A)
    (t : Proof J n) : (t.map p.symm).map (f ∘ p) = t.map f := by
  induction t with
  | hidden => rfl
  | leaf => simp [Proof.map]
  | branch _ _ left right => simp only [Proof.map,left,right]

variable {F : Type} [Field F] {s : Schedule} (pos : Fin s.queries ↪ s.Position)

def reorder (o : Opening F s) : Opening F s :=
  ⟨o.sent ∘ slot pos,o.tree.map (slot pos).symm⟩

theorem same_check (o : Opening F s) (fmt : Layout (Cube s.shape.depth F))
    (root : Security.Digest) (path : Binary.Path F s.shape.depth 0)
    (y : Fin s.queries → F) :
    (reorder pos o).check fmt root path pos (y ∘ slot pos) =
      o.check fmt root path (sorted pos) y := by
  have hash := relabel (slot pos) (fun j => restore path (y j) (o.sent j)) o.tree
  have eq : (∀ j, (o.tree.map (slot pos).symm).opening 0 (pos j).val = some j) ↔
      ∀ j, o.tree.opening 0 (sorted pos j).val = some j := by
    constructor
    · intro read i
      obtain ⟨j,rfl⟩ := (slot pos).surjective i
      rw [at_slot]
      specialize read j
      rw [Proof.opening_map] at read
      simpa using congrArg (Option.map (slot pos)) read
    · intro read j
      rw [Proof.opening_map,← at_slot pos j,read]
      simp
  unfold Opening.check reorder
  dsimp only
  dsimp only [Function.comp_def] at hash ⊢
  rw [hash,eq]

end Ironwood.Boundary.PositionSwap
