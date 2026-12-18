import Privacy.Points

/-! Fold the public claim, add each fresh evaluation once, and mix
anchors and old openings at a stage boundary. The public mask term
travels separately through the same folds in Fold.install. -/
noncomputable section
namespace Ironwood.Privacy.RS.Query
open Concrete Offline DriftLab.Binary
open Ironwood.Outer (Equation Link)
open Ironwood.Composition (Word)
open scoped Classical
set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096

/-- Fix any folding and mixing challenges. At the two links the last
fresh weights come from the link draw. The terminal stage has no outgoing
mix, so none of its exit weights affect the sent fields. -/
structure Rounds (s : Outer.Schedule) where
  r : Fin s.shape.depth → F
  fresh : ∀ i : Fin s.shape.depth, Fin (s.shape.fresh i.val) → F
  anchors : Fin s.shape.anchors → F
  links : Fin s.queries → F

namespace Running
variable {s : Outer.Schedule} {m n : ℕ}

abbrev Form (m n : ℕ) := Table F m n →ₗ[F] F

/-- The mathematical transpose, also used by the outer verifier. -/
def vector (q : Form m n) : Table F m n := fun i j => q (Equation.basisVector i j)

theorem dot_vector (q : Form m n) (x : Table F m n) : Equation.dot (vector q) x = q x := by
  have h := (Equation.claim_iff (⟨q,q x⟩ : Equation F m n) x).mpr rfl
  simpa [Equation.claim,Sum.holds,Sum.value,vector,Equation.dot] using h

variable (r : Rounds s) (points : ∀ i : Fin s.shape.depth, Fin (s.shape.fresh i.val) → Point F s.shape.m i.val)
  (q : Form s.shape.m s.shape.depth)

def advance (k : Fin s.shape.depth) (f : Form s.shape.m (k.val+1)) : Form s.shape.m k.val :=
  Equation.dot (fold (r.r k) (vector f)) +
    ∑ j, r.fresh k j • Equation.dot (weight (points k j))

def run (k : ℕ) (hk : k ≤ s.shape.depth) : Form s.shape.m k :=
  Nat.decreasingInduction (motive := fun k _ => Form s.shape.m k)
    (fun i hi => advance r points ⟨i,hi⟩) q hk

def transfer (c : Coins s) (layout : Table F s.shape.m 0 ≃ₗ[F] Table F m n) : Form m n :=
  let anchors := ∑ j, r.anchors j • Equation.dot (weight (suffixPoint (c.anchors j) (Nat.zero_le _)))
  let links := ∑ j, r.links j • (LinearMap.proj (c.sample j)).comp
    (c.code.encode.comp (LinearMap.proj (Fin.elim0 : Bits 0)))
  (run r c.fresh q 0 (Nat.zero_le _) + anchors + links).comp layout.symm.toLinearMap

variable {p : Plan} {d : ℕ} {c : Coins s} {t : Input s} {v : Word} {α : F} {w : Masks}

private theorem dot_add (q u x : Table F m n) (a : F) :
    Equation.dot (q + a • u) x = Equation.dot q x + a * Equation.dot u x := by
  simp [Equation.dot,add_mul,Finset.sum_add_distrib,Finset.mul_sum,mul_assoc]

private theorem fold_add (q u : Table F m (n+1)) (a b : F) :
    fold b (q + a • u) = fold b q + a • fold b u := by
  funext i j
  simp [fold,side]
  ring

/-- Value of the running equation on a difference of two words. The
first term includes the batches and the second tracks the mask weight. -/
def score (f : Form m n) (a : F) (u x : Table F m n) := f x + a * Equation.dot u x

theorem reverse (stage : AtStage p d c t) (same : c.r = r.r)
    (coeff : ∀ i, c.coeff i = vector (run r c.fresh q (i.val+1) i.isLt) +
      α • atDepth t c.r (i.val+1) i.isLt (scatter w))
    (nz : ∀ i, c.r i ≠ 0) (sent : disclose c t v = 0)
    (exit : score (run r c.fresh q 0 (Nat.zero_le _)) α
       (atDepth t c.r 0 (Nat.zero_le _) (scatter w)) (atDepth t c.r 0 (Nat.zero_le _) v) = 0) :
    score q α (t (scatter w)) (t v) = 0 := by
  have go (k : ℕ) (hk : k ≤ s.shape.depth) :
      score (run r c.fresh q k hk) α (atDepth t c.r k hk (scatter w)) (atDepth t c.r k hk v) = 0 := by
    induction k with
    | zero => exact exit
    | succ k ih =>
      let i : Fin s.shape.depth := ⟨k,hk⟩
      have prev := ih i.isLt.le
      have zero := congrFun (congrArg Prod.snd (congrArg Prod.snd sent)) i
      have msg := congrArg Prod.fst zero
      have fresh (j) : Equation.dot (weight (c.fresh i j)) (atDepth t c.r k i.isLt.le v) = 0 := by
        have pair := congrFun (congrArg Prod.snd (congrArg Prod.snd zero)) j
        change eval _ _ = _
        rw [stage.next i,eval_fold]
        have a : eval (c.fresh i j) (side false (atDepth t c.r (i.val+1) i.isLt v)) = 0 := congrArg Prod.fst pair
        have b : eval (c.fresh i j) (side true (atDepth t c.r (i.val+1) i.isLt v)) = 0 := congrArg Prod.snd pair
        simp [a,b]
      have step : run r c.fresh q k i.isLt.le = advance r c.fresh i (run r c.fresh q (k+1) hk) :=
        Nat.decreasingInduction_succ_left _ _ hk _
      unfold score at prev
      rw [step,advance,LinearMap.add_apply,LinearMap.sum_apply] at prev
      simp only [LinearMap.smul_apply, smul_eq_mul, fresh, mul_zero, Finset.sum_const_zero,add_zero] at prev
      have folded : Equation.dot (fold (c.r i) (c.coeff i))
          (fold (c.r i) (atDepth t c.r (k+1) hk v)) = 0 := by
        rw [coeff,fold_add,dot_add]
        rw [stage.next i,stage.next i,← same] at prev
        exact prev
      have before := cancelPair _ _ _ (nz i) (congrArg Prod.fst msg) (congrArg Prod.snd msg) folded
      rw [coeff,dot_add,dot_vector] at before
      exact before
  have top := go s.shape.depth le_rfl
  have eq : atDepth t c.r s.shape.depth le_rfl = t := by cases stage <;> rfl
  simpa only [eq,run,Nat.decreasingInduction_self] using top

theorem split_dot (u x : Table F (n+m) 0) :
    Equation.dot (Link.splitColumn F n m u) (Link.splitColumn F n m x) = Equation.dot u x := by
  simp only [Equation.dot,LinearMap.coe_mk,AddHom.coe_mk]
  conv_rhs => rw [Fintype.sum_unique]
  rw [← Fintype.sum_prod_type' (fun i j => (Link.splitColumn F n m u) i j *
    (Link.splitColumn F n m x) i j)]
  apply Fintype.sum_equiv (Fin.appendEquiv n m)
  intro a
  rfl

private theorem opened (stage : AtStage p d c t) (depth : s.shape.depth = 4)
    (sent : disclose c t v = 0) (j : Fin s.queries) :
    c.code.encode (atDepth t c.r 0 (Nat.zero_le _) v Fin.elim0) (c.sample j) = 0 := by
  have h := readLink c t v j
  simp only [sent,Prod.fst_zero,Pi.zero_apply,map_zero] at h
  cases stage with
  | first => exact (h.trans (combineFour _ _ _ _)).symm
  | second => exact (h.trans (combineFour _ _ _ _)).symm
  | third => contradiction

abbrev out (c : Coins s) (t : Input s) := atDepth t c.r 0 (Nat.zero_le _)

theorem boundary (stage : AtStage p d c t) (depth : s.shape.depth = 4)
    (sent : disclose c t v = 0)
    (layout : Table F s.shape.m 0 ≃ₗ[F] Table F m n)
    (preserve : ∀ u x, Equation.dot (layout u) (layout x) = Equation.dot u x)
    (next : score (transfer r q c layout) α
       (layout (out c t (scatter w))) (layout (out c t v)) = 0) :
    score (run r c.fresh q 0 (Nat.zero_le _)) α (out c t (scatter w)) (out c t v) = 0 := by
  have anchors (j) : Equation.dot (weight (suffixPoint (c.anchors j) (Nat.zero_le _)))
      (out c t v) = 0 := stage.projected (congrArg Prod.snd sent) j 0 (Nat.zero_le _)
  have links := opened stage depth sent
  simp only [score,transfer,LinearMap.comp_apply,LinearEquiv.coe_coe,LinearEquiv.symm_apply_apply,
    LinearMap.add_apply,LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul,
    LinearMap.proj_apply,anchors,show ∀ j, c.code.encode (out c t v Fin.elim0) (c.sample j) = 0 from links,
    mul_zero,Finset.sum_const_zero,add_zero,preserve] at next
  exact next

end Running
end Ironwood.Privacy.RS.Query
