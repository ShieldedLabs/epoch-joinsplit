import Privacy.Wire
import Privacy.Endpoints

/-! Reconstruct the public field view on a difference of two words.
Zero in the chosen coordinates must imply zero in the whole view. -/
noncomputable section
namespace Ironwood.Privacy.RS.Offline
open Drift.Probability Drift.Binary Concrete Drift.Coding
open Ironwood.Composition (Word)
open Ironwood.Outer (Equation)
open scoped Classical
set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096
variable {s : Ironwood.Outer.Schedule} {m n : ℕ}

/-- All OOD and sumcheck messages are on the wire verbatim. -/
private theorem messages {l : ℕ} (lane : Fin l → Leaf s →ₗ[F] F) (d : Disclosure s)
    (h : ∀ i, readField lane d i = 0) : d.2 = 0 := by
  refine Prod.ext (funext fun j => h (.inr (.inl j))) (funext fun i => ?_)
  let f := fun k => h (.inr (.inr ⟨i,k⟩))
  exact Prod.ext (Prod.ext (f (.inl false)) (f (.inl true)))
    (Prod.ext (funext fun j => f (.inr (.inl j))) (funext fun j =>
      Prod.ext (f (.inr (.inr (j,false)))) (f (.inr (.inr (j,true))))))

private theorem openLink (c : Coins s) (reg : ∀ i, c.r i ≠ 1) (d : Disclosure s)
    (h : ∀ i, readField (linkLane c) d i = 0) : d = 0 := by
  refine Prod.ext (funext fun j => ?_) (messages _ _ h)
  let zero := (index s.shape.depth).symm 0
  have other (k : Bits s.shape.depth) (ne : k ≠ zero) : d.1 j k = 0 := by
    have e : (index _ k).val ≠ 0 := fun a => ne ((Equiv.eq_symm_apply _).mpr (Fin.ext a))
    have hk : linkLane c (index _ k) (d.1 j) = 0 := h (.inl (j,index _ k))
    simpa only [linkLane,e,ite_false,Equiv.symm_apply_apply,LinearMap.proj_apply] using hk
  have hz : linkLane c 0 (d.1 j) = 0 := h (.inl (j,0))
  simp only [linkLane,Fin.val_zero,ite_true,LinearMap.sum_apply,
    LinearMap.smul_apply,LinearMap.proj_apply,smul_eq_mul] at hz
  rw [Finset.sum_eq_single zero (fun k _ ne => by rw [other k ne,mul_zero])
    (by simp)] at hz
  funext k
  by_cases e : k = zero
  · subst k
    have zz : zero = fun _ => false := by
      apply (index _).injective
      rw [show index _ zero = 0 from (index _).apply_symm_apply _]
      apply Fin.ext
      change 0 = ∑ j : Fin s.shape.depth, (finTwoEquiv.symm false).val * 2^j.val
      exact (Finset.sum_eq_zero fun _ _ => zero_mul _).symm
    apply (mul_eq_zero.mp hz).resolve_left
    rw [zz,basis]
    exact Finset.prod_ne_zero_iff.mpr fun i _ => sub_ne_zero.mpr (reg _).symm
  · exact other k e

private def combine (f : Cube m F →ₗ[F] F) (r : Fin n → F) (t : Table F m n) :=
  ∑ i, basis r i * f (t i)

private theorem peel (f : Cube m F →ₗ[F] F) (r : Fin (n+1) → F) (t : Table F m (n+1)) :
    combine f r t = combine f (Fin.tail r) (fold (r 0) t) := by
  unfold combine
  rw [← Fintype.sum_equiv (Fin.consEquiv fun _ => Bool)
    (fun z => basis r (Fin.cons z.1 z.2) * f (t (Fin.cons z.1 z.2))) _ (fun _ => rfl),
    Fintype.sum_prod_type,Fintype.sum_bool,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp only [basis,Fin.prod_univ_succ, Fin.cons_zero,Fin.cons_succ,Fin.tail_def,
    Bool.false_eq_true,ite_false,ite_true,fold,side,Pi.add_apply,Pi.smul_apply,
    map_add,map_smul,smul_eq_mul]
  ring

private theorem done (f : Cube m F →ₗ[F] F) (r : Fin 0 → F) (t : Table F m 0) :
    combine f r t = f (t Fin.elim0) := by
  unfold combine
  rw [Fintype.sum_unique]
  simp only [basis,Finset.univ_eq_empty,Finset.prod_empty,one_mul]
  exact congrArg (fun i => f (t i)) (Subsingleton.elim _ _)

theorem readLink (c : Coins s) (t : Input s) (v : Word) (j : Fin s.queries) :
    linkLane c 0 ((disclose c t v).1 j) = combine
      ((LinearMap.proj (c.sample j)).comp c.code.encode) (c.r ∘ Fin.rev) (t v) := by
  simp only [linkLane,Fin.val_zero,ite_true,LinearMap.sum_apply,
      LinearMap.smul_apply,LinearMap.proj_apply,smul_eq_mul]
  apply Finset.sum_congr rfl
  intro i _
  change _ * c.code.encode (t v i) (addr _ ((addr _).symm (c.sample j))) = _
  rw [(addr s.logN).apply_symm_apply (c.sample j)]
  rfl

theorem combineFour (f : Cube m F →ₗ[F] F) (r : Fin 4 → F) (t : Layer m 4) (v : Word) :
    combine f (r ∘ Fin.rev) (t v) = f (reduce r 0 4 le_rfl t v Fin.elim0) := by
  rw [peel,peel,peel,peel,done]
  rfl

private theorem combineFive (f : Cube m F →ₗ[F] F) (r : Fin 5 → F) (t : Layer m 5) (v : Word) :
    combine f (r ∘ Fin.rev) (t v) = f (reduce r 0 5 le_rfl t v Fin.elim0) := by
  rw [peel,peel,peel,peel,peel,done]
  rfl

private theorem lastLink (p : Plan) (v : Word) (h : p.terminal v = 0)
    (j : Fin S₃.queries) :
    linkLane p.third 0 ((disclose p.third p.last v).1 j) = 0 := by
  refine (readLink _ _ _ _).trans ((combineFive _ p.third.r p.last v).trans ?_)
  change p.third.code.encode (p.terminal v Fin.elim0) (p.third.sample j) = 0
  rw [h]
  exact congrFun (map_zero p.third.code.encode) _

/-- Public linear system on the terminal head. The last five fresh
points and 27 projected anchors determine the missing 32 coordinates. -/
def Head (c : Coins S₃) : Prop :=
  ∀ t : Table F 7 0,
    (∀ j : Fin 96, t Fin.elim0 ((index 7).symm ⟨32+j.val,by omega⟩) = 0) →
    (∀ j, eval (suffixPoint (c.anchors j) (Nat.zero_le _)) t = 0) →
    (∀ j, eval (c.fresh ⟨0,by decide⟩ j) t = 0) → t = 0

private theorem finalRight (p : Plan) (v : Word) (endZero : p.terminal v = 0)
    (nz : p.third.r ⟨0,by decide⟩ ≠ 0) (j : Fin 5)
    (left : (((disclose p.third p.last v).2.2 ⟨0,by decide⟩).2.2 j).1 = 0) :
    (((disclose p.third p.last v).2.2 ⟨0,by decide⟩).2.2 j).2 = 0 := by
  let i : Fin S₃.shape.depth := ⟨0,by decide⟩
  let t : Table F 7 1 := atDepth p.last p.third.r 1 (by decide) v
  let q : Point F 7 0 := p.third.fresh i j
  change eval q (side false t) = 0 at left
  have h : eval q (fold (p.third.r i) t) = 0 := by
    change eval q (p.terminal v) = 0
    rw [endZero]; simp [eval]
  rw [eval_fold,left,mul_zero,zero_add] at h
  exact (mul_eq_zero.mp h).resolve_left nz

private theorem lastOpen (p : Plan) (v : Word) (reg : ∀ i, p.third.r i ≠ 0 ∧ p.third.r i ≠ 1)
    (endZero : p.terminal v = 0) (h : ∀ i, finalRead (p.view v) i = 0) :
    disclose p.third p.last v = 0 := by
  apply openLink p.third (fun i => (reg i).2)
  rintro (⟨j,k⟩|i)
  · change Fin 32 at k
    refine Fin.cases (lastLink p v endZero j) (fun a => ?_) k
    exact h (.inl (j,a))
  · rcases i with j | ⟨j,b|k|w⟩
    · exact (AtStage.third (p := p)).backwards (w := v) j
        (fun k => h (.inr (.inl ⟨k,.inr (.inl j)⟩))) endZero
    · exact h (.inr (.inl ⟨j,.inl b⟩))
    · exact h (.inr (.inl ⟨j,.inr (.inl k)⟩))
    · rcases w with ⟨k,b⟩
      cases b
      · exact h (.inr (.inl ⟨j,.inr (.inr k)⟩))
      · change Fin 5 at j
        induction j using Fin.cases with
        | zero =>
          exact finalRight p v endZero (reg _).1 k
            (h (.inr (.inl ⟨0,.inr (.inr k)⟩)))
        | succ a => exact h (.inr (.inr (.inl ⟨a,k⟩)))

theorem cancelPair (q t : Table F m (n+1)) (r : F) (nz : r ≠ 0)
    (a : Equation.dot (side false q) (side false t) = 0)
    (b : Equation.dot (side true q - side false q) (side true t - side false t) = 0)
    (exit : Equation.dot (fold r q) (fold r t) = 0) : Equation.dot q t = 0 := by
  let z : Sum F m (n+1) := ⟨0,q,Equation.dot q t⟩
  have ok : z.holds t := by simp [Sum.holds,z,Sum.value,Equation.dot]
  have step := Sum.honest ok r
  have e : (z.advance (z.message t) r).value (fold r t) = 0 := by
    simpa [z,Sum.advance,Sum.value,Equation.dot,fold,side] using exit
  have top : (z.message t).slope = 0 := by simp [z,Sum.message,side]
  have low : (z.message t).atZero = 0 := by simpa [z,Sum.message,Sum.value,side,Equation.dot] using a
  have high : (z.message t).constant = 0 := by
    simpa [z,Sum.message,side,Equation.dot,mul_comm] using b
  unfold Sum.holds at step
  rw [e] at step
  change 0 = (z.message t).atPoint (Equation.dot q t) r at step
  simpa [Sum.Cubic.atPoint,low,high,top,nz,eq_comm] using step

structure FoldChecks (p : Plan) : Prop where
  first : ∀ i, p.first.r i ≠ 0 ∧ p.first.r i ≠ 1
  second : ∀ i, p.second.r i ≠ 0 ∧ p.second.r i ≠ 1
  third : ∀ i, p.third.r i ≠ 0 ∧ p.third.r i ≠ 1

/-- The legacy release test also checks terminal solvability. -/
structure Regular (p : Plan) : Prop where
  head : Head p.third
  folds : FoldChecks p

/-- The mask announcement is determined by the bridge, disclosures
and terminal word. The sender proves this by reversing the folds. -/
structure Equations (p : Plan) (c : Claim) : Prop extends FoldChecks p where
  announcement : ∀ v, c.lhs v = 0 →
    disclose p.first Plan.start v = 0 → disclose p.second p.middle v = 0 →
    disclose p.third p.last v = 0 → p.terminal v = 0 → Equation.dot (scatter p.weights) v = 0

/-- The analysis coordinates determine the whole view, even if the actual
wire loses rank. In particular the verifier may fail to recover the head. -/
theorem Equations.replay {p : Plan} {c : Claim} (e : Equations p c)
    (v : Word) (eq : c.lhs v = 0) (h : p.wire v = 0) : p.view v = 0 := by
  have last (j) : finalRead (p.view v) j = 0 := congrFun h (.inr (.inr j))
  have t : p.terminal v = 0 := by
    funext i j
    rw [Subsingleton.elim i Fin.elim0,← (index 7).symm_apply_apply j]
    exact last (.inr (.inr (.inr (index 7 j))))
  have d := lastOpen p v e.third t last
  have b := openLink p.second (fun i => (e.second i).2) (disclose p.second p.middle v)
    (fun j => congrFun h (.inr (.inl j)))
  have a := openLink p.first (fun i => (e.first i).2) (disclose p.first Plan.start v)
    (fun j => congrFun h (.inl j))
  exact Prod.ext (e.announcement v eq a b d t) (Prod.ext a (Prod.ext b (Prod.ext d t)))

end Ironwood.Privacy.RS.Offline
