import Privacy.RSView

/-! On a difference of two words, zero anchor values and zero transmitted
slopes force both endpoints to vanish. Fresh endpoints are sent directly. -/
noncomputable section
namespace Ironwood.Privacy.RS.Concrete
open DriftLab.Binary Ironwood.Composition
open scoped Classical
set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096

inductive AtStage (p : Plan) : {s : Outer.Schedule} → ℕ → Coins s → Input s → Prop
  | first : AtStage p 0 p.first Plan.start
  | second : AtStage p 4 p.second p.middle
  | third : AtStage p 8 p.third p.last

variable {p : Plan} {s : Outer.Schedule} {d : ℕ} {c : Coins s} {t : Input s} {w : Word}

theorem AtStage.invisible (a : AtStage p d c t) (view : p.view w = 0) :
    disclose c t w = 0 := by
  cases a with
  | first => exact congrArg (fun y : View => y.2.1) view
  | second => exact congrArg (fun y : View => y.2.2.1) view
  | third => exact congrArg (fun y : View => y.2.2.2.1) view

theorem AtStage.next (a : AtStage p d c t) (k : Fin s.shape.depth) (w : Word) :
    atDepth t c.r k.val k.isLt.le w =
      fold (c.r k) (atDepth t c.r (k.val+1) k.isLt w) := by
  cases a <;> fin_cases k <;> rfl

private theorem flat (j : Fin s.shape.anchors) (k : Fin s.shape.depth)
    (slope : ((disclose c t w).2.2 k).2.1 j = 0) (b : Bool) :
    eval (suffixPoint (c.anchors j) (n := k.val) k.isLt.le)
      (side b (atDepth t c.r (k.val+1) k.isLt w)) =
    eval (suffixPoint (c.anchors j) (n := k.val+1) k.isLt)
      (atDepth t c.r (k.val+1) k.isLt w) := by
  let q := suffixPoint (c.anchors j) (n := k.val+1) k.isLt
  let u := atDepth t c.r (k.val+1) k.isLt w
  have rest : (Fin.tail q.1,q.2) = suffixPoint (c.anchors j) (n := k.val) k.isLt.le := by
    refine Prod.ext (funext fun i => ?_) rfl
    dsimp [q,suffixPoint,Fin.tail]
    apply congrArg (c.anchors j).1
    exact Fin.ext (by dsimp; omega)
  change Outer.Equation.dot (weight (suffixPoint (c.anchors j) (n := k.val) k.isLt.le))
    (side true u - side false u) = 0 at slope
  rw [map_sub,sub_eq_zero] at slope
  have step := eval_split (⟨q,0⟩ : Evaluation F s.shape.m (k.val+1)) u
  rw [eval_fold] at step
  change eval q u = (1-q.1 0) * eval (Fin.tail q.1,q.2) (side false u) +
    q.1 0 * eval (Fin.tail q.1,q.2) (side true u) at step
  rw [rest] at step
  change eval _ (side true u) = eval _ (side false u) at slope
  rw [slope] at step
  cases b
  · linear_combination -step
  · rw [slope]; linear_combination -step

private theorem endpoints (h : (disclose c t w).2 = 0)
    (j : Fin s.shape.anchors) (k : Fin s.shape.depth)
    (prior : eval (suffixPoint (c.anchors j) (n := k.val+1) k.isLt)
      (atDepth t c.r (k.val+1) k.isLt w) = 0) (b : Bool) :
    eval (suffixPoint (c.anchors j) (n := k.val) k.isLt.le)
      (side b (atDepth t c.r (k.val+1) k.isLt w)) = 0 := by
  exact (flat j k (congrFun (congrArg Prod.fst (congrArg Prod.snd
    (congrFun (congrArg Prod.snd h) k))) j) b).trans prior

/-- With zero slope the evaluation stays constant through the fold.
So the terminal word and the slopes also recover the entry answers. -/
theorem AtStage.backwards (a : AtStage p d c t) (j : Fin s.shape.anchors)
    (slopes : ∀ k, ((disclose c t w).2.2 k).2.1 j = 0)
    (last : atDepth t c.r 0 (Nat.zero_le _) w = 0) :
    (disclose c t w).2.1 j = 0 := by
  have atLevel (k : ℕ) (hk : k ≤ s.shape.depth) :
      eval (suffixPoint (c.anchors j) hk) (atDepth t c.r k hk w) = 0 := by
    induction k with
    | zero => rw [last]; simp [eval]
    | succ k ih =>
      let i : Fin s.shape.depth := ⟨k,hk⟩
      have h := ih (Nat.le_of_succ_le hk)
      rw [a.next i,eval_fold,flat j i (slopes i) false,flat j i (slopes i) true] at h
      linear_combination h
  have q : suffixPoint (c.anchors j) (n := s.shape.depth) le_rfl = c.anchors j := by
    simp [suffixPoint]
  have e : atDepth t c.r s.shape.depth le_rfl = t := by cases a <;> rfl
  have h := atLevel _ le_rfl
  rw [q,e] at h
  exact h

theorem AtStage.projected (a : AtStage p d c t) (h : (disclose c t w).2 = 0)
    (j : Fin s.shape.anchors) (k : ℕ) (hk : k ≤ s.shape.depth) :
    eval (suffixPoint (c.anchors j) hk) (atDepth t c.r k hk w) = 0 := by
  induction hk using Nat.decreasingInduction with
  | self =>
    have q : suffixPoint (c.anchors j) (n := s.shape.depth) le_rfl = c.anchors j := by
      simp [suffixPoint]
    rw [q]
    have e : atDepth t c.r s.shape.depth le_rfl = t := by cases a <;> rfl
    rw [e]
    exact congrFun (congrArg Prod.fst h) j
  | of_succ k hk ih =>
    let i : Fin s.shape.depth := ⟨k,hk⟩
    rw [a.next i,eval_fold,endpoints h j i ih false,endpoints h j i ih true]
    simp

def Sent (c : Coins s) (k : Fin s.shape.depth) (q : Point F s.shape.m k.val) :=
  (∃ j, q = suffixPoint (c.anchors j) k.isLt.le) ∨ ∃ j, q = c.fresh k j

theorem AtStage.endpoints (a : AtStage p d c t) (view : p.view w = 0)
    {k : Fin s.shape.depth} {q : Point F s.shape.m k.val} (sent : Sent c k q) (b : Bool) :
    eval q (side b (atDepth t c.r (k.val+1) k.isLt w)) = 0 := by
  have h : (disclose c t w).2 = 0 := congrArg Prod.snd (a.invisible view)
  rcases sent with ⟨j,rfl⟩ | ⟨j,rfl⟩
  · exact Concrete.endpoints h j k (a.projected h j _ k.isLt) b
  have pair := congrFun (congrArg Prod.snd (congrArg Prod.snd
    (congrFun (congrArg Prod.snd h) k))) j
  cases b
  · exact congrArg Prod.fst pair
  · exact congrArg Prod.snd pair

end Ironwood.Privacy.RS.Concrete
