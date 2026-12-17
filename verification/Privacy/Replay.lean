import Privacy.Wire

/-! Reconstruct the public field view on a difference of two words.
A transmitted zero at every coordinate must imply a zero full view. -/
noncomputable section
namespace Ironwood.Privacy.RS.Offline
open Drift.Core DriftLab.Binary Concrete Ironwood.Coding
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

private theorem readLink (c : Coins s) (t : Input s) (v : Word) (j : Fin s.queries) :
    linkLane c 0 ((disclose c t v).1 j) = combine
      ((LinearMap.proj (c.sample j)).comp c.code.encode) (c.r ∘ Fin.rev) (t v) := by
  simp only [linkLane,Fin.val_zero,ite_true,LinearMap.sum_apply,
      LinearMap.smul_apply,LinearMap.proj_apply,smul_eq_mul]
  apply Finset.sum_congr rfl
  intro i _
  change _ * c.code.encode (t v i) (addr _ ((addr _).symm (c.sample j))) = _
  rw [(addr s.logN).apply_symm_apply (c.sample j)]
  rfl

private theorem combineFour (f : Cube m F →ₗ[F] F) (r : Fin 4 → F) (t : Layer m 4) (v : Word) :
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

private theorem project (q : Point F m (n+1)) (t : Table F m (n+1)) (r : F)
    (atQ : eval q t = 0)
    (slope : Equation.dot (weight (Fin.tail q.1,q.2)) (side true t - side false t) = 0) :
    eval (Fin.tail q.1,q.2) (fold r t) = 0 := by
  rw [map_sub,sub_eq_zero] at slope
  have step := eval_split (⟨q,0⟩ : Evaluation F m (n+1)) t
  rw [eval_fold] at step
  change eval _ (side true t) = eval _ (side false t) at slope
  change eval q t = (1-q.1 0) * eval (Fin.tail q.1,q.2) (side false t) +
    q.1 0 * eval (Fin.tail q.1,q.2) (side true t) at step
  rw [eval_fold,slope]
  rw [atQ,slope] at step
  linear_combination -step

private theorem projected (p : Plan) (v : Word) (h : (disclose p.third p.last v).2 = 0)
    (j : Fin S₃.shape.anchors) :
    eval (suffixPoint (p.third.anchors j) (Nat.zero_le _)) (p.terminal v) = 0 := by
  let t (n : ℕ) (hn : n ≤ 5) := atDepth p.last p.third.r n hn v
  let q (n : ℕ) (hn : n ≤ 5) := suffixPoint (n := n) (p.third.anchors j) hn
  have step (i : Fin 5) (e : eval (q (i.val+1) i.isLt) (t (i.val+1) i.isLt) = 0) :
      eval (q i.val i.isLt.le) (t i.val i.isLt.le) = 0 := by
    have slope := congrFun (congrArg Prod.fst (congrArg Prod.snd
      (congrFun (congrArg Prod.snd h) i))) j
    have tail : (Fin.tail (q (i.val+1) i.isLt).1,(q (i.val+1) i.isLt).2) =
        q i.val i.isLt.le := by
      refine Prod.ext (funext fun a => ?_) rfl
      dsimp [q, suffixPoint,Fin.tail]
      apply congrArg (p.third.anchors j).1
      exact Fin.ext (by change 5 - (i.val + 1) + (a.val+1) = 5 - i.val + a.val; omega)
    have ht : t i.val i.isLt.le = fold (p.third.r i) (t (i.val+1) i.isLt) := by
      fin_cases i <;> rfl
    rw [ht,← tail]
    apply project _ _ _ e
    rw [tail]
    exact slope
  exact step 0 (step 1 (step 2 (step 3 (step 4 (congrFun (congrArg Prod.fst h) j)))))

private theorem terminal (p : Plan) (v : Word) (head : Head p.third)
    (tail : ∀ j : Fin 96, p.terminal v Fin.elim0 ((index 7).symm ⟨32+j.val,by omega⟩) = 0)
    (h : (disclose p.third p.last v).2 = 0) : p.terminal v = 0 := by
  apply head _ tail (projected p v h)
  intro j
  let i : Fin S₃.shape.depth := ⟨0,by decide⟩
  have endpoints := congrFun (congrArg Prod.snd (congrArg Prod.snd
      (congrFun (congrArg Prod.snd h) i))) j
  let t : Table F 7 1 := atDepth p.last p.third.r 1 (by decide) v
  let q : Point F 7 0 := p.third.fresh i j
  have hl : eval q (side false t) = 0 := congrArg Prod.fst endpoints
  have hr : eval q (side true t) = 0 := congrArg Prod.snd endpoints
  change eval q (fold (p.third.r i) t) = 0
  rw [eval_fold,hl,hr,mul_zero,mul_zero,add_zero]

private theorem lastOpen (p : Plan) (v : Word) (reg : ∀ i, p.third.r i ≠ 1)
    (endZero : p.terminal v = 0)
    (h : ∀ i, readField (s := S₃) (n := 31) (fun j => LinearMap.proj ((index 5).symm j.succ))
      (disclose p.third p.last v) i = 0) : disclose p.third p.last v = 0 := by
  apply openLink p.third reg
  rintro (⟨j,k⟩|i)
  · change Fin 32 at k
    refine Fin.cases (lastLink p v endZero j) (fun a => ?_) k
    exact h (.inl (j,a))
  · rcases i with j | ⟨j,b|k|w⟩
    · exact h (.inr (.inl j))
    · exact h (.inr (.inr ⟨j,.inl b⟩))
    · exact h (.inr (.inr ⟨j,.inr (.inl k)⟩))
    · rcases w with ⟨k,b⟩
      exact h (.inr (.inr ⟨j,.inr (.inr (k,b))⟩))

/-- Before and after one fold, in reverse order. The after form excludes
the next mix. Both are pulled back to the same input coordinates. -/
def pairings (c : Coins s) (t : Input s) : List (Scalar × Scalar) :=
  List.ofFn fun i : Fin s.shape.depth =>
    let u := atDepth t c.r (i.val+1) i.isLt
    ((Equation.dot (c.coeff i)).comp u,
     (Equation.dot (fold (c.r i) (c.coeff i))).comp (Mask.folded (c.r i) u))

/-- Every gap between consecutive pairings is a public combination
of transmitted fields (fresh endpoints, projected anchors and links). -/
def Batches (wire : Word →ₗ[F] Wire) : List (Scalar × Scalar) → Scalar → Scalar → Prop
  | [], finish, initial => finish = initial
  | (before,after) :: rest, finish, initial =>
    (∃ mix : Wire →ₗ[F] F, finish = after + mix.comp wire) ∧
    Batches wire rest before initial

private theorem cancelPair (q t : Table F m (n+1)) (r : F) (nz : r ≠ 0)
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

private theorem backwards {c : Coins s} {t : Input s} {v : Word}
    (nz : ∀ i, c.r i ≠ 0) (sent : (disclose c t v).2 = 0)
    (w : Scalar × Scalar) (hw : w ∈ pairings c t) : w.2 v = 0 → w.1 v = 0 := by
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hw
  have h := congrArg Prod.fst (congrFun (congrArg Prod.snd sent) i)
  exact cancelPair (c.coeff i) (atDepth t c.r (i.val+1) i.isLt v)
    (c.r i) (nz i) (congrArg Prod.fst h) (congrArg Prod.snd h)

private theorem traceBack {v : Word} {wire : Word →ₗ[F] Wire} (hw : wire v = 0)
    {l : List (Scalar × Scalar)} {y x : Scalar} (b : Batches wire l y x)
    (step : ∀ w ∈ l, w.2 v = 0 → w.1 v = 0) (hy : y v = 0) : x v = 0 := by
  induction l generalizing y with
  | nil => exact (congrArg (fun f : Scalar => f v) b).symm.trans hy
  | cons w l ih =>
    obtain ⟨⟨mix,rfl⟩,rest⟩ := b
    rw [LinearMap.add_apply,LinearMap.comp_apply,hw,map_zero,add_zero] at hy
    exact ih rest (fun a h => step a (List.mem_cons_of_mem _ h)) (step w List.mem_cons_self hy)

/-- These are local public identities, with no witness or masks to solve for.
The first pairing adds the mask equation. The final pairing evaluates
the terminal word. Intermediate mixes may use arbitrary public weights. -/
structure Equations (p : Plan) (c : Claim) : Prop where
  masks : ∀ r, c.form (scatter r) = 0
  head : Head p.third
  first : ∀ i, p.first.r i ≠ 0 ∧ p.first.r i ≠ 1
  second : ∀ i, p.second.r i ≠ 0 ∧ p.second.r i ≠ 1
  third : ∀ i, p.third.r i ≠ 0 ∧ p.third.r i ≠ 1
  updates : ∃ (α : F) (final : Table F 7 0 →ₗ[F] F), α ≠ 0 ∧ Batches p.wire
    (pairings p.third p.last ++ pairings p.second p.middle ++ pairings p.first Plan.start)
    (final.comp p.terminal) (c.form + α • Equation.dot (scatter p.weights))

/-- A position-only RS identity. The old evaluation factors through the
new sampled evaluations after splitting the coefficients into lanes.
Only the two encoders and addresses enter this test. -/
def Covered {u : Ironwood.Outer.Schedule} (old : Coins s) (next : Coins u)
    (split : Table F s.shape.m 0 ≃ₗ[F] Table F u.shape.m u.shape.depth)
    (q : Fin s.queries) : Prop :=
  ∀ t : Table F s.shape.m 0,
    (∀ k j, next.code.encode (split t j) (next.sample k) = 0) →
    old.code.encode (t Fin.elim0) (old.sample q) = 0

private theorem openingZero (c : Coins s) (t : Input s) (v : Word)
    (h : (disclose c t v).1 = 0) (q : Fin s.queries) (j : Bits s.shape.depth) :
    c.code.encode (t v j) (c.sample q) = 0 := by
  have e := congrFun (congrFun h q) j
  change c.code.encode (t v j) (addr _ ((addr _).symm (c.sample q))) = 0 at e
  rwa [(addr s.logN).apply_symm_apply (c.sample q)] at e

/-- Only the folded reading of a covered position can be omitted. -/
structure Links (p : Plan) (keep : Finset Index) : Prop where
  first : ∀ j, Sum.inl j ∉ keep → ∃ q, j = .inl (q,0) ∧
    Covered p.first p.second (Ironwood.Outer.Link.splitColumn F 4 12) q
  second : ∀ j, Sum.inr (.inl j) ∉ keep → ∃ q, j = .inl (q,0) ∧
    Covered p.second p.third (Ironwood.Outer.Link.splitColumn F 5 7) q
  last : ∀ j, Sum.inr (.inr j) ∈ keep

/-- Public observations used by the solver. The observer still sees the full view. -/
def kept (p : Plan) (keep : Finset Index) : Word →ₗ[F] (↥keep → F) :=
  LinearMap.pi fun j => (LinearMap.proj j.val).comp p.wire

/-- Recover the terminal openings first. They determine omitted readings
in the middle stage, which in turn determines those in the first stage. -/
theorem Equations.replay {p : Plan} {c : Claim} {keep : Finset Index}
    (e : Equations p c) (links : Links p keep)
    (x : Word) (hx : c.form x = 0) (r : Masks) (h : kept p keep (x - scatter r) = 0) :
    p.view (x - scatter r) = 0 := by
  let v := x - scatter r
  have known (i : Index) (hi : i ∈ keep) : p.wire v i = 0 := congrFun h ⟨i,hi⟩
  have last (j) : p.wire v (.inr (.inr j)) = 0 := known _ (links.last j)
  have fields (i : StageIndex S₃ 31) :
      readField (s := S₃) (n := 31) (fun j => LinearMap.proj ((index 5).symm j.succ))
        (disclose p.third p.last v) i = 0 := last (.inl i)
  have t := terminal p v e.head (fun i => last (.inr i)) (messages _ _ fields)
  have d := lastOpen p v (fun i => (e.third i).2) t fields
  have middle (j) : p.wire v (.inr (.inl j)) = 0 := by
    by_cases hj : Sum.inr (.inl j) ∈ keep
    · exact known _ hj
    obtain ⟨q,rfl,covered⟩ := links.second j hj
    change linkLane p.second 0 ((disclose p.second p.middle v).1 q) = 0
    refine (readLink _ _ _ _).trans ((combineFour _ p.second.r p.middle v).trans ?_)
    exact covered (reduce p.second.r 0 4 le_rfl p.middle v)
      (openingZero p.third p.last v (congrArg Prod.fst d))
  have b : disclose p.second p.middle v = 0 :=
    openLink p.second (fun i => (e.second i).2) _ middle
  have first (j) : p.wire v (.inl j) = 0 := by
    by_cases hj : Sum.inl j ∈ keep
    · exact known _ hj
    obtain ⟨q,rfl,covered⟩ := links.first j hj
    change linkLane p.first 0 ((disclose p.first Plan.start v).1 q) = 0
    refine (readLink _ _ _ _).trans ((combineFour _ p.first.r Plan.start v).trans ?_)
    exact covered (reduce p.first.r 0 4 le_rfl Plan.start v)
      (openingZero p.second p.middle v (congrArg Prod.fst b))
  have a : disclose p.first Plan.start v = 0 :=
    openLink p.first (fun i => (e.first i).2) _ first
  have hw : p.wire v = 0 := by
    funext i
    rcases i with i|i|i
    · exact first i
    · exact middle i
    · exact last i
  obtain ⟨α,final,nz,updates⟩ := e.updates
  have firstZero := traceBack (v := v) hw updates (by
    intro w h
    rcases List.mem_append.mp h with h|h
    · rcases List.mem_append.mp h with h|h
      · exact backwards (fun i => (e.third i).1) (congrArg Prod.snd d) w h
      · exact backwards (fun i => (e.second i).1) (congrArg Prod.snd b) w h
    · exact backwards (fun i => (e.first i).1) (congrArg Prod.snd a) w h)
    (by rw [LinearMap.comp_apply,t,map_zero])
  have eq : c.form v = 0 := by unfold v; rw [map_sub,hx,e.masks,sub_zero]
  rw [LinearMap.add_apply,eq,zero_add,LinearMap.smul_apply,smul_eq_mul] at firstZero
  exact Prod.ext ((mul_eq_zero.mp firstZero).resolve_left nz)
    (Prod.ext a (Prod.ext b (Prod.ext d t)))

end Ironwood.Privacy.RS.Offline
