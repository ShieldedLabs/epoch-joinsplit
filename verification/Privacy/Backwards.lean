import Privacy.Carry
import Privacy.Probes
import Privacy.Response
import Privacy.Sumcheck

/-!
# From local equations to a global solution

We solve one fold at a time, starting at the end. Each free direction
must leave later answers unchanged. Lean combines these individual
changes to realize any prescribed output.
-/
noncomputable section
namespace Ironwood.Privacy.RS.Query
open Matrix
open scoped Classical

open Fold Concrete
set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096

open Offline

/-- Retained coordinates plus the three high tails at each stage. -/
abbrev Output (keep : Finset Index) := (↥keep → F) × (Fin 3 → Fin 9 → F) × (Fin 3 → Fin 27 → F) × (Fin 3 → Fin 6 → F)

def output (p : Plan) (keep : Finset Index) (m : Masks) : Output keep :=
  let v := scatter m
  (kept p keep v,
   fun j i => (lane p.first Plan.start v (smallLane j)).coeff (S₁.queries + i.val),
   fun j i => (lane p.second p.middle v (smallLane j)).coeff (S₂.queries + i.val),
   fun j i => (lane p.third p.last v (largeLane j)).coeff (S₃.queries + i.val))

private theorem output_size_aux (K I : Type) [Fintype K] [Fintype I] [DecidableEq I] :
    Fintype.card ((I → K) × (Fin 3 → Fin 9 → K) × (Fin 3 → Fin 27 → K) ×
      (Fin 3 → Fin 6 → K)) = Fintype.card K ^ (Fintype.card I + 126) := by
  simp only [Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,← pow_mul,← pow_add]

theorem output_size (keep : Finset Index) :
    Fintype.card (Output keep) = Fintype.card F ^ (Fintype.card ↥keep + 126) :=
  output_size_aux F ↥keep

variable {n : ℕ} {keep : Finset Index}
  {blocks : ∀ i, Block n i} {p : Plan}
  {z : Draws n}

/-- The only local question is about a difference invisible to the
observer. If it reaches a fold as a fixed-exit change, which readings
of its odd prefix must vanish? -/
def LocalZero (keep : Finset Index) (blocks : ∀ i, Block n i) (p : Plan) : Prop :=
  ∀ m, p.view (scatter m) = 0 → (output p keep m).2 = 0 →
    ∀ i v, layerMap p i.val m = layerMap p i.val (Fold.change i p v) →
      (blocks i).read v = 0

variable {c : Claim}

private theorem LocalZero.detect (s : LocalZero keep blocks p)
    (sources : ∀ i, (blocks i).Sources p z)
    (free : ∀ r, c.form (scatter r) = 0) (eq : Equations p c) (links : Links p keep)
    (m : Masks) (h : output p keep m = 0) :
    terminalMap p m = 0 ∧ ∀ i v, layerMap p i.val m = layerMap p i.val (Fold.change i p v) →
      (blocks i).measure p z v = 0 := by
  have view := eq.replay links (scatter m) (free m) (congrArg Prod.fst h)
  have wire : p.wire (scatter m) = 0 := by rw [Plan.wire,LinearMap.comp_apply,view,map_zero]
  constructor
  · funext a
    exact congrFun (congrFun (congrArg (fun y : View => y.2.2.2.2) view)
      Fin.elim0) ((Ironwood.Coding.index 7).symm a)
  intro i v layer
  have direct := s m view (congrArg Prod.snd h) i v layer
  have points := (blocks i).probe_zero (sources i) eq view layer
  refine Prod.ext direct ?_
  funext j
  change (blocks i).residual z p v j = 0
  unfold Block.residual
  cases finSumFinEquiv.symm j with
  | inl a => exact congrFun points a
  | inr a =>
    have zero : sums i z p m a = 0 := by simp [sums,unpack,wire]
    rwa [sums_congr i z layer,sums_change i z eq] at zero

def Block.actual {i : Fin 13} (b : Block n i) (p : Plan) (z : Draws n) :
    Matrix (Fin (recovery i).forms) (Fin (recovery i).free) F :=
  Matrix.of fun j l => b.residual z p (direction i b.corrections l) j

theorem Block.actual_eq {i : Fin 13} (b : Block n i) (base : Crossing.Input n → Plan)
    (alpha : Draws.alpha z ≠ 0) (eq : Offline.Equations (prepare base z) c) :
    b.actual (prepare base z) z = b.system (b.inputs (prepare base) z) := by
  ext j l
  exact congrFun (b.residual_direction z base alpha eq l) j

private theorem Block.diagonal {i} (b : Block n i) (p : Plan) (z : Draws n)
    (v : Fin (recovery i).free → F) :
    b.measure p z (∑ l, v l • direction i b.corrections l) = (0, b.actual p z *ᵥ v) := by
  have zero (l) : (b.measure p z (direction i b.corrections l)).1 = 0 := b.fixed l
  have column (l) : (b.measure p z (direction i b.corrections l)).2 =
      fun j => b.actual p z j l := rfl
  rw [map_sum]
  apply Prod.ext
  · simp [Prod.fst_sum,zero]
  · funext j
    simp [Prod.snd_sum,column,Finset.sum_apply,mulVec,dotProduct,mul_comm]

private theorem matrix_onto {m n : ℕ} (M : Matrix (Fin m) (Fin n) F)
    (good : ¬∀ cols, (M.submatrix id cols).det = 0) : Function.Surjective M.mulVec := by
  push Not at good
  obtain ⟨cols,h⟩ := good
  intro y
  obtain ⟨v,rfl⟩ := Matrix.mulVec_surjective_iff_isUnit.mpr
    ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr h)) y
  refine ⟨∑ j, Pi.single (cols j) (v j), ?_⟩
  rw [mulVec_sum]
  funext i
  simp [Finset.sum_apply,mulVec_single,mulVec,dotProduct,mul_comm]

private theorem Block.ontoBoth {i} (b : Block n i)
    (good : ¬∀ cols, ((b.actual p z).submatrix id cols).det = 0) :
    Function.Surjective (b.measure p z) := by
  intro y
  obtain ⟨x,hx⟩ := b.onto y.1
  obtain ⟨v,hv⟩ := matrix_onto (b.actual p z) good (y.2 - (b.measure p z x).2)
  refine ⟨x + ∑ l, v l • direction i b.corrections l, ?_⟩
  rw [map_add,b.diagonal,hv]
  exact Prod.ext (by simp only [Prod.fst_add,add_zero]; exact hx) (by simp)

abbrev Targets (blocks : ∀ i, Block n i) := (Fin 128 → F) × (∀ i, Coordinates (blocks i))

/-- Choose one odd prefix per local target. Equal outputs force equal
terminal words. Then consider the last fold where the targets differ.
Earlier changes vanish there and later changes cancel, leaving just
one fixed-exit difference. -/
theorem LocalZero.solve {a : Pattern} (s : LocalZero a.keep blocks p)
    (sources : ∀ i, (blocks i).Sources p z)
    (closed : a.Closed) (shape : ∀ i, (blocks i).positions.carried = a.carried i)
    (free : ∀ r, c.form (scatter r) = 0) (eq : Equations p c) (links : Links p a.keep)
    (good : ∀ i, ¬∀ cols, (((blocks i).actual p z).submatrix id cols).det = 0) :
    Function.Surjective (output p a.keep) := by
  choose lift hit using fun i => (blocks i).ontoBoth (good i)
  let part := fun (y : Targets blocks) i => Fold.change i p (lift i (y.2 i))
  let make := fun (y : Targets blocks) => Fold.finish p y.1 + ∑ i, part y i
  apply Function.Surjective.of_comp (g := make)
  apply Function.Bijective.surjective
  apply (Fintype.bijective_iff_injective_and_card _).2
  refine ⟨?_,?_⟩
  · intro x y h
    change output p a.keep (make x) = output p a.keep (make y) at h
    have diff : output p a.keep (make x - make y) = output p a.keep (make x) - output p a.keep (make y) := by
      simp [output,lane]
      exact ⟨rfl,rfl,rfl⟩
    rw [h,sub_self] at diff
    obtain ⟨ht,detect⟩ := s.detect sources free eq links _ diff
    have top (a) : terminalMap p (make a) = a.1 := by
      simp [make,part,terminal_finish eq,terminal_change _ _ eq]
    rw [map_sub,top,top,sub_eq_zero] at ht
    refine Prod.ext ht (funext fun i => ?_)
    induction i using (wellFounded_gt : WellFounded ((· > ·) : Fin 13 → Fin 13 → Prop)).induction with
    | h i ih =>
      have layer : layerMap p i.val (make x - make y) =
          layerMap p i.val (Fold.change i p (lift i (x.2 i) - lift i (y.2 i))) := by
        simp only [make,ht,add_sub_add_left_eq_sub,← Finset.sum_sub_distrib,map_sum]
        rw [Finset.sum_eq_single i]
        · rw [Fold.change_sub]
        · intro j _ ne
          rcases ne.lt_or_gt with lt|gt
          · rw [map_sub,Fold.later j _ eq i lt,Fold.later j _ eq i lt,sub_zero]
          · simp only [part,ih j gt,sub_self,map_zero]
        · simp
      have e := detect i _ layer
      rwa [map_sub,hit,hit,sub_eq_zero] at e
  · unfold Targets
    rw [output_size,Fintype.card_prod,Fintype.card_fun,Fintype.card_pi]
    simp only [Coordinates,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,
      ← pow_add,Finset.prod_pow_eq_pow_sum,a.count blocks closed shape]

end Ironwood.Privacy.RS.Query
