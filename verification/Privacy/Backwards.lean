import Privacy.Direct
import Privacy.Weights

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

variable {n : ℕ} {Y : Type} {observe : Masks → Y}
  {blocks : ∀ i, Block n i} {p : Plan}
  {z : Draws n}

abbrev Coordinates {i} (b : Block n i) := (b.Index → F) × (Fin (recovery i).forms → F)

def move {i} (b : Block n i) (p : Plan) (j : Fin (recovery i).free) :=
  Fold.change i p (direction i b.corrections j)

/-- Identify the effect of changes on the sender's outputs. Interpolation
and the low corrections are derived from the position check in Block. -/
structure Steps (size : ℕ) (observe : Masks → Y) (blocks : ∀ i, Block n i) (p : Plan)
    (z : Draws n) where
  count : 128 + ∑ i, (Fintype.card (blocks i).Index + (recovery i).forms) = size
  read : Y → (Fin 128 → F) × (∀ i, Coordinates (blocks i))
  localRead : ∀ i, (ℕ → F) →ₗ[F] Coordinates (blocks i)
  agrees : ∀ m, read (observe m) = (terminalMap p m, fun i => localRead i (layerMap p i.val m))
  fixedExit : ∀ i v, localRead i (layerMap p i.val (Fold.change i p v)) =
    ((blocks i).read v, (blocks i).residual z p v)

variable {size : ℕ} {c : Claim}

def Steps.effect (s : Steps size observe blocks p z) (i : Fin 13) :=
  (s.localRead i).comp (layerMap p i.val)

private theorem Steps.later (s : Steps size observe blocks p z) (eq : Offline.Equations p c)
    (i j : Fin 13) (lt : i < j) (v) : s.effect j (Fold.change i p v) = 0 := by
  rw [effect,LinearMap.comp_apply,Fold.later i v eq j lt,map_zero]

def Block.actual {i : Fin 13} (b : Block n i) (p : Plan) (z : Draws n) :
    Matrix (Fin (recovery i).forms) (Fin (recovery i).free) F :=
  Matrix.of fun j l => b.residual z p (direction i b.corrections l) j

theorem Block.actual_eq {i : Fin 13} (b : Block n i) (base : Crossing.Input n → Plan)
    (alpha : Draws.alpha z ≠ 0) (eq : Offline.Equations (prepare base z) c) :
    b.actual (prepare base z) z = b.system (b.inputs (prepare base) z) := by
  ext j l
  exact congrFun (b.residual_direction z base alpha eq l) j

private theorem Steps.diagonal (s : Steps size observe blocks p z) (i)
    (v : Fin (recovery i).free → F) :
    s.effect i (∑ l, v l • move (blocks i) p l) = (0, (blocks i).actual p z *ᵥ v) := by
  have zero (l) : (s.effect i (move (blocks i) p l)).1 = 0 :=
    (congrArg Prod.fst (s.fixedExit i _)).trans ((blocks i).fixed l)
  have column (l) : (s.effect i (move (blocks i) p l)).2 = fun j => (blocks i).actual p z j l :=
    congrArg Prod.snd (s.fixedExit i _)
  rw [map_sum]
  apply Prod.ext
  · simp [Prod.fst_sum,zero]
  · funext j
    simp [Prod.snd_sum,column,Finset.sum_apply,mulVec,dotProduct,mul_comm]

private theorem onto {m n : ℕ} (M : Matrix (Fin m) (Fin n) F)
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

theorem Steps.solve [Fintype Y] (s : Steps size observe blocks p z)
    (eq : Offline.Equations p c) (card : Fintype.card Y = Fintype.card F ^ size)
    (good : ∀ i, ¬∀ cols, (((blocks i).actual p z).submatrix id cols).det = 0) :
    Function.Surjective observe := by
  have reach : Function.Surjective (s.read ∘ observe) := by
    rintro ⟨t,y⟩
    have suffix (l : ℕ) (h : l ≤ 13) :
        ∃ m, terminalMap p m = t ∧ ∀ j : Fin 13, 13 ≤ j.val + l → s.effect j m = y j := by
      induction l with
      | zero => exact ⟨Fold.finish p t,terminal_finish eq t,fun j _ => by omega⟩
      | succ l ih =>
        obtain ⟨m,ht,done⟩ := ih (by omega)
        let i : Fin 13 := ⟨12-l,by omega⟩
        let gap := y i - s.effect i m
        obtain ⟨x,hx⟩ := (blocks i).onto gap.1
        let a := Fold.change i p x
        obtain ⟨v,hv⟩ := onto ((blocks i).actual p z) (good i) (gap.2 - (s.effect i a).2)
        refine ⟨m + (a + ∑ l, v l • move (blocks i) p l),?_,?_⟩
        · simp [a,move,ht,terminal_change _ _ eq]
        intro j hj
        rw [map_add]
        by_cases e : i = j
        · subst j
          rw [map_add,s.diagonal,hv]
          suffices h : s.effect i a + (0, gap.2 - (s.effect i a).2) = gap by
            rw [h]; exact add_sub_cancel _ _
          exact Prod.ext (by simp only [Prod.fst_add,add_zero]; exact (congrArg Prod.fst (s.fixedExit i x)).trans hx) (by simp)
        have pos : i.val = 12-l := rfl
        have lt : i < j := by omega
        simp only [map_add,map_sum,map_smul,a,move,s.later eq i j lt,smul_zero,
          Finset.sum_const_zero,add_zero]
        exact done j (by omega)
    obtain ⟨m,ht,hm⟩ := suffix 13 le_rfl
    exact ⟨m,(s.agrees m).trans (Prod.ext ht (funext fun i => hm i (by omega)))⟩
  have bij : Function.Bijective s.read := by
    apply (Fintype.bijective_iff_surjective_and_card _).2
    refine ⟨Function.Surjective.of_comp reach, ?_⟩
    rw [card,Fintype.card_prod,Fintype.card_fun,Fintype.card_pi]
    simp only [Coordinates,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,
      ← pow_add,Finset.prod_pow_eq_pow_sum,s.count]
  intro y
  obtain ⟨m,h⟩ := reach (s.read y)
  exact ⟨m,bij.1 h⟩

end Ironwood.Privacy.RS.Query
