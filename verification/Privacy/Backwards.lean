import Privacy.Direct
import Privacy.Sumcheck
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

abbrev Coordinates {i} (b : Block n i) := (b.Index → F) × (Fin (recovery i).forms → F)

def move {i} (b : Block n i) (p : Plan) (j : Fin (recovery i).free) :=
  Fold.change i p (direction i b.corrections j)

abbrev Readings {i} (b : Block n i) := (b.Index → F) × (Fin (recovery i).probes → F)

/-- It remains to identify the direct and OOD readings on the wire.
The two sumcheck coordinates per fold are supplied by Fold.sums_change. -/
structure Steps (keep : Finset Index) (blocks : ∀ i, Block n i) (p : Plan)
    (z : Draws n) where
  count : 128 + ∑ i, (Fintype.card (blocks i).Index + (recovery i).forms) =
    Fintype.card ↥keep + 126
  localRead : ∀ i, (ℕ → F) →ₗ[F] Readings (blocks i)
  known : ∀ m, p.view (scatter m) = 0 → (output p keep m).2 = 0 →
    ∀ i, localRead i (layerMap p i.val m) = 0
  fixedExit : ∀ i v, localRead i (layerMap p i.val (Fold.change i p v)) =
    ((blocks i).read v, (blocks i).probe z v)

variable {c : Claim}

private def combine {i} (b : Block n i) (x : Readings b) (g : Fin 2 → F) : Coordinates b :=
  (x.1, fun a => Sum.elim x.2 g (finSumFinEquiv.symm a))

def Steps.effect (s : Steps keep blocks p z) (i : Fin 13) : Masks →ₗ[F] Coordinates (blocks i) where
  toFun m := combine (blocks i) (s.localRead i (layerMap p i.val m)) (sums i z p m)
  map_add' x y := by
    simp only [map_add,combine]
    refine Prod.ext ?_ ?_; · rfl
    funext a
    simp only [Prod.snd_add,Pi.add_apply]
    cases finSumFinEquiv.symm a <;> rfl
  map_smul' a x := by
    simp only [map_smul,combine]
    refine Prod.ext ?_ ?_; · rfl
    funext j
    simp only [Prod.smul_snd,Pi.smul_apply]
    cases finSumFinEquiv.symm j <;> rfl

/-- The existing replay theorem supplies the entire terminal word.
No inverse for the 32 omitted coordinates is needed in the rank proof. -/
private theorem Steps.detect (s : Steps keep blocks p z)
    (eq : Equations p c) (links : Links p keep) (m : Masks) (h : output p keep m = 0) :
    terminalMap p m = 0 ∧ ∀ i, s.effect i m = 0 := by
  have view := eq.replay links (scatter m) (eq.masks m) 0 (by
    rw [map_zero,sub_zero]; exact congrArg Prod.fst h)
  rw [map_zero,sub_zero] at view
  have wire : p.wire (scatter m) = 0 := by rw [Plan.wire,LinearMap.comp_apply,view,map_zero]
  constructor
  · funext a
    exact congrFun (congrFun (congrArg (fun y : View => y.2.2.2.2) view)
      Fin.elim0) ((Ironwood.Coding.index 7).symm a)
  intro i
  have zero : sums i z p m = 0 := by
    funext j
    simp [sums,unpack,wire]
  simp only [effect,LinearMap.coe_mk,AddHom.coe_mk,s.known m view (congrArg Prod.snd h),zero,combine]
  refine Prod.ext ?_ ?_; · rfl
  funext a
  dsimp only
  cases finSumFinEquiv.symm a <;> rfl

private theorem Steps.fixed (s : Steps keep blocks p z) (eq : Equations p c) (i) (v) :
    s.effect i (Fold.change i p v) = ((blocks i).read v, (blocks i).residual z p v) := by
  simp only [effect,LinearMap.coe_mk,AddHom.coe_mk,s.fixedExit,funext (sums_change i z eq v)]
  rfl

private theorem Steps.later (s : Steps keep blocks p z) (eq : Equations p c)
    (i j : Fin 13) (lt : i < j) (v) : s.effect j (Fold.change i p v) = 0 := by
  simp only [effect,LinearMap.coe_mk,AddHom.coe_mk,Fold.later i v eq j lt,map_zero,
    sums_later i z eq v j lt,combine]
  refine Prod.ext ?_ ?_; · rfl
  funext a
  dsimp only
  cases finSumFinEquiv.symm a <;> rfl

def Block.actual {i : Fin 13} (b : Block n i) (p : Plan) (z : Draws n) :
    Matrix (Fin (recovery i).forms) (Fin (recovery i).free) F :=
  Matrix.of fun j l => b.residual z p (direction i b.corrections l) j

theorem Block.actual_eq {i : Fin 13} (b : Block n i) (base : Crossing.Input n → Plan)
    (alpha : Draws.alpha z ≠ 0) (eq : Offline.Equations (prepare base z) c) :
    b.actual (prepare base z) z = b.system (b.inputs (prepare base) z) := by
  ext j l
  exact congrFun (b.residual_direction z base alpha eq l) j

private theorem Steps.diagonal (s : Steps keep blocks p z) (eq : Equations p c) (i)
    (v : Fin (recovery i).free → F) :
    s.effect i (∑ l, v l • move (blocks i) p l) = (0, (blocks i).actual p z *ᵥ v) := by
  have zero (l) : (s.effect i (move (blocks i) p l)).1 = 0 :=
    (congrArg Prod.fst (s.fixed eq i _)).trans ((blocks i).fixed l)
  have column (l) : (s.effect i (move (blocks i) p l)).2 = fun j => (blocks i).actual p z j l :=
    congrArg Prod.snd (s.fixed eq i _)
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

private theorem transfer {X Y Z : Type} [Fintype Y] [Fintype Z] (f : X → Y) (g : X → Z)
    (card : Fintype.card Z = Fintype.card Y) (reach : Function.Surjective g)
    (detect : ∀ a b, f a = f b → g a = g b) : Function.Surjective f := by
  obtain ⟨r,hr⟩ := reach.hasRightInverse
  have inj : Function.Injective (f ∘ r) := fun a b h =>
    (hr a).symm.trans ((detect _ _ h).trans (hr b))
  exact Function.Surjective.of_comp ((Fintype.bijective_iff_injective_and_card _).2 ⟨inj,card⟩).2

theorem Steps.solve (s : Steps keep blocks p z)
    (eq : Offline.Equations p c) (links : Links p keep)
    (good : ∀ i, ¬∀ cols, (((blocks i).actual p z).submatrix id cols).det = 0) :
    Function.Surjective (output p keep) := by
  apply transfer (output p keep) (fun m => (terminalMap p m, fun i => s.effect i m))
  · rw [output_size,Fintype.card_prod,Fintype.card_fun,Fintype.card_pi]
    simp only [Coordinates,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,
      ← pow_add,Finset.prod_pow_eq_pow_sum,s.count]
  · rintro ⟨t,y⟩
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
          rw [map_add,s.diagonal eq,hv]
          suffices h : s.effect i a + (0, gap.2 - (s.effect i a).2) = gap by
            rw [h]; exact add_sub_cancel _ _
          exact Prod.ext (by simp only [Prod.fst_add,add_zero]; exact (congrArg Prod.fst (s.fixed eq i x)).trans hx) (by simp)
        have pos : i.val = 12-l := rfl
        have lt : i < j := by omega
        simp only [map_add,map_sum,map_smul,a,move,s.later eq i j lt,smul_zero,
          Finset.sum_const_zero,add_zero]
        exact done j (by omega)
    obtain ⟨m,ht,hm⟩ := suffix 13 le_rfl
    exact ⟨m,Prod.ext ht (funext fun i => hm i (by omega))⟩
  intro x y h
  have diff : output p keep (x-y) = output p keep x - output p keep y := by
    simp [output,lane]
    exact ⟨rfl,rfl,rfl⟩
  rw [h,sub_self] at diff
  obtain ⟨ht,he⟩ := s.detect eq links _ diff
  simp only [map_sub,sub_eq_zero] at ht he
  exact Prod.ext ht (funext he)

end Ironwood.Privacy.RS.Query
