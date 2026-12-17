module
public import Ironwood.Outer.Stages
public import Ironwood.Outer.Batch
public import Ironwood.Coding.Index

/-! The last column has 128 coordinates. The prover sends the last 96.
The restricted evaluation map on the first 32 must be invertible. Neither
the running claim nor the sampled positions participate in the solve. -/
@[expose] public section
noncomputable section
namespace Ironwood.Outer.Terminal
open DriftLab Binary Folding
open scoped Classical

abbrev Exit (F : Type) := State F Third.shape 0
abbrev Column (F : Type) := Table F 7 0
abbrev Head (F : Type) := Fin 32 → F
abbrev Tail (F : Type) := Fin 96 → F

variable {F : Type} [Field F]

def join (u : Head F) (v : Tail F) : Column F :=
  fun _ i => Fin.appendEquiv 32 96 (u,v) (Ironwood.Coding.index 7 i)

def split (h : Column F) : Head F × Tail F :=
  (Fin.appendEquiv 32 96).symm (h Fin.elim0 ∘ (Ironwood.Coding.index 7).symm)

omit [Field F] in
theorem split_join (u : Head F) (v : Tail F) : split (join u v) = (u,v) := by
  unfold split
  have e : join u v Fin.elim0 ∘ (Ironwood.Coding.index 7).symm =
      Fin.appendEquiv 32 96 (u,v) := by
    funext i
    simp [join]
  rw [e,Equiv.symm_apply_apply]

omit [Field F] in
theorem join_split (h : Column F) : join (split h).1 (split h).2 = h := by
  funext j i
  have e := congrFun ((Fin.appendEquiv 32 96).apply_symm_apply
    (h Fin.elim0 ∘ (Ironwood.Coding.index 7).symm)) (Ironwood.Coding.index 7 i)
  rw [Subsingleton.elim j (Fin.elim0 : Bits 0)]
  simpa only [split,join,Function.comp_apply,Equiv.symm_apply_apply] using e

private theorem separate (u : Head F) (v : Tail F) :
    join u v = join u 0 + join 0 v := by
  funext j i
  change Fin.append u v _ = Fin.append u (0 : Tail F) _ + Fin.append (0 : Head F) v _
  generalize Ironwood.Coding.index 7 i = k
  exact Fin.addCases (m := 32) (n := 96)
    (motive := fun k => Fin.append u v k =
      Fin.append u (0 : Tail F) k + Fin.append (0 : Head F) v k)
    (fun i => by simp) (fun i => by simp) k

variable (x : Exit F)
abbrev Index (x : Exit F) := Fin Third.shape.anchors ⊕ Fin x.count

def pending : Index x → Evaluation F 7 0 := Sum.elim x.anchors x.fresh

def applyHead (u : Head F) (i : Index x) := eval (pending x i).point (join u 0)

def residual (v : Tail F) (i : Index x) :=
  (pending x i).value - eval (pending x i).point (join 0 v)

def regular := x.count = 5 ∧ Function.Bijective (applyHead x)

def reconstruct (v : Tail F) : Option (Column F) :=
  if ok : regular x then
    some (join ((Equiv.ofBijective _ ok.2).symm (residual x v)) v)
  else none

theorem system (u : Head F) (v : Tail F) :
    applyHead x u = residual x v ↔ ∀ i, (pending x i).holds (join u v) := by
  rw [funext_iff,separate u v]
  apply forall_congr'
  intro i
  rw [applyHead,residual,eq_sub_iff_add_eq]
  exact (congrArg (· = (pending x i).value)
    (map_add (Equation.dot (weight (pending x i).point)) (join u 0) (join 0 v))).symm.to_iff

/-- Exact specification, including the singular and wrong-count cases. -/
theorem reconstruct_iff (v : Tail F) (h : Column F) :
    reconstruct x v = some h ↔ regular x ∧ (split h).2 = v ∧
      (∀ i, (x.anchors i).holds h) ∧ ∀ i, (x.fresh i).holds h := by
  unfold reconstruct
  split
  · rename_i ok
    let e := Equiv.ofBijective _ ok.2
    constructor
    · intro found
      cases found
      have eqs := (system x (e.symm (residual x v)) v).mp (e.apply_symm_apply _)
      exact ⟨ok,congrArg Prod.snd (split_join _ _),fun i => eqs (.inl i),fun i => eqs (.inr i)⟩
    · rintro ⟨_,rfl,anc,fresh⟩
      have all : ∀ i, (pending x i).holds (join (split h).1 (split h).2) := by
        rw [join_split]
        exact Sum.rec anc fresh
      have sol : e (split h).1 = residual x (split h).2 := (system x _ _).mpr all
      change some (join (e.symm _) _) = some h
      rw [← sol,e.symm_apply_apply,join_split]
  · rename_i bad
    simp [bad]

theorem reject (v : Tail F) : reconstruct x v = none ↔ ¬regular x := by
  unfold reconstruct
  split <;> simp_all

end Ironwood.Outer.Terminal
