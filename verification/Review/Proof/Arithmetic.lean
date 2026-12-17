import Review.Proof.Rules

/-! Charge one multiply-add per summand, including the first. The basis
change, degree check, evaluation and folding are ordinary circuits. -/
noncomputable section
namespace Review.Cost
open Ironwood Polynomial DriftLab.Binary
open scoped Classical
variable {X I J : Type} {l : X → Commitment.History} {g : Bank X} {n m d : ℕ}

theorem products (s : Finset I) (a b : X → I → F)
    (ha : ∀ i, Cost l g (fun x => a x i) 0) (hb : ∀ i, Cost l g (fun x => b x i) 0) :
    Cost l g (fun x => ∑ i ∈ s, a x i * b x i) s.card := by
  induction s using Finset.induction_on with
  | empty => simpa using (fixed (log := l) (g := g) (0 : F))
  | @insert i s h ih =>
    rw [Finset.card_insert_of_notMem h]
    simpa [Finset.sum_insert h] using (ha i).fma (hb i) ih

private theorem dot (s : Finset I) (a : X → I → F) (b : I → F)
    (ha : ∀ i, Cost l g (fun x => a x i) 0) :
    Cost l g (fun x => ∑ i ∈ s, a x i * b i) s.card :=
  products s a (fun _ => b) ha fun i => .fixed (b i)

theorem linear [Fintype I] [Fintype J] (M : (I → F) →ₗ[F] (J → F))
    {a : X → I → F} (ha : Cost l g a n) :
    Cost l g (fun x => M (a x)) (n + Fintype.card I * Fintype.card J) := by
  refine ha.use ?_
  intro t _ input
  rw [Nat.mul_comm]
  refine tab fun j => ?_
  let B := Pi.basisFun F I
  refine (dot Finset.univ a (fun i => M (B i) j) input.atIdx).rewrite ?_
  intro x
  have e := congrArg (fun v => M v j) (B.sum_repr (a x))
  simpa [B,map_sum,Finset.sum_apply] using e

theorem eval (z : F) {p : X → Poly} (hp : Cost l g p n) (size : Fits d p) :
    Cost l g (fun x => (p x).eval z) (n+d+1) := by
  rw [add_assoc]
  refine hp.use ?_
  intro t _ w
  refine (dot (Finset.range (d+1)) (fun x i => (p x).coeff i)
    (fun i => z^i) w.coeff |>.pad (by simp)).rewrite ?_
  intro x
  exact (eval_eq_sum_range' (Nat.lt_succ_of_le (size x)) z).symm

theorem zeroes (s : Finset ℕ) {p : X → Poly} (w : Cost l g p 0) :
    Cost l g (fun x => ∀ i ∈ s, (p x).coeff i = 0) (2*s.card) := by
  induction s using Finset.induction_on with
  | empty => simpa using (fixed (log := l) (g := g) True)
  | @insert i s h ih =>
    rw [Finset.card_insert_of_notMem h]
    refine (((w.coeff i).eq (.fixed 0)).and ih |>.pad (by omega)).rewrite ?_
    intro x
    simp

theorem coords [Fintype I] {k : ℕ} (M : degreeLT F k →ₗ[F] (I → F))
    {p : X → Poly} (hp : Cost l g p n) (size : Fits d p) :
    Cost l g (fun x => if h : p x ∈ degreeLT F k then M ⟨p x,h⟩ else 0)
      (n + 2*(d+1) + k + k*Fintype.card I) := by
  rw [add_assoc,add_assoc]
  refine hp.use ?_
  intro t _ w
  let s := Finset.Ico k (d+1)
  have test : Cost l t (fun x => p x ∈ degreeLT F k) (2*(d+1)) := by
    refine ((zeroes s w).pad (by simp [s])).rewrite ?_
    intro x
    simp only [s,Finset.mem_Ico,mem_degreeLT,degree_lt_iff_coeff_zero]
    exact propext ⟨fun h i hi => if e : i < d+1 then h i ⟨hi,e⟩ else
      coeff_eq_zero_of_natDegree_lt (by have := size x; omega),fun h i hi => h i hi.1⟩
  refine test.use ?_
  intro u inc ok
  let e := degreeLTEquiv F k
  let a := fun x i => if p x ∈ degreeLT F k then (p x).coeff (i : Fin k).val else 0
  have gate : Cost l u a k := by
    refine gather (n := 1) (fun i => ok.choose ((w.more inc).coeff i) (.fixed 0) .field) (by simp)
  have mapped := linear (M.comp e.symm.toLinearMap) gate
  rw [Fintype.card_fin] at mapped
  refine mapped.rewrite ?_
  intro x
  split
  · rename_i h
    have eq : a x = e ⟨p x,h⟩ := by funext i; simp only [a,ite_eq_left h]; rfl
    simp [eq]
  · rename_i h
    simp [show a x = 0 by funext i; simp [a,h]]

private theorem peel {b j : ℕ} (p : Path F b j) (lt : j < b) :
    ∃ q r, p = Path.push q r := by
  cases p with
  | start => omega
  | push q r => exact ⟨q,r,rfl⟩

private theorem length {b j : ℕ} (p : Path F b j) : j ≤ b := by
  induction p <;> omega

private theorem foldAt {b : ℕ} (a : X → Cube b F) (ha : Cost l g a 0)
    (d j : ℕ) (height : b = j+d) (p : X → Path F b j) (hp : Cost l g p 0) (i : Bits j) :
    Cost l g (fun x => (p x).apply (a x) i) (4*(2^d-1)) := by
  induction d generalizing j with
  | zero =>
    subst b
    have e (x : X) : p x = .start := by
      cases p x with
      | start => rfl
      | push q r => have := length q; omega
    simpa [e,Path.apply] using ha.atIdx i
  | succ d ih =>
    choose q r eq using fun x => peel (p x) (by omega)
    rw [show p = fun x => (q x).push (r x) from funext eq] at hp ⊢
    have parts := hp.unpush
    have prev := ih (j+1) (by omega) q parts.fst
    have left := ((Cost.fixed 1).sub parts.snd).mul (prev (Fin.cons false i))
    have right := parts.snd.mul (prev (Fin.cons true i))
    refine (left.plus right).pad ?_
    rw [pow_succ]
    have := Nat.two_pow_pos d
    omega

theorem fold {b : ℕ} {p : X → Path F b 0} {a : X → Cube b F}
    (hp : Cost l g p 0) (ha : Cost l g a 0) :
    Cost l g (fun x => (p x).apply (a x) Fin.elim0) (4*2^b) :=
  (foldAt a ha b 0 (by omega) p hp Fin.elim0).pad (by omega)

end Review.Cost
