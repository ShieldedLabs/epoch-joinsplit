import Review.Commitment.RootHistory

/-! For a fixed public session identifier, charge each fresh compression
that hits one of the previously named digests. In the remaining case
the leftmost leaf is predictable from the prior cache. -/
noncomputable section
namespace Review.Root
open Drift Binary Ironwood Boundary OuterProof Commitment Finset Privacy.RS
open Privacy.RS.Concrete (scatter S₁)
open FiatShamir.Blake3 (Digest Block Answer)
open scoped Privacy.Bridge Classical BigOperators
set_option synthInstance.maxSize 5000
set_option maxRecDepth 6000
set_option maxHeartbeats 550000
open Outer.Family
attribute [local irreducible] Finset.expect Tree.build

variable (h : Online.Log)

private def rate := (known h).card / (2:ℝ)^256

private theorem worst {Y : Type} [Fintype Y] (f : Y → ℕ) (y : Y) : f y ≤ univ.sup f :=
  le_sup (f := f) (mem_univ y)

private theorem hits {A : Type} (p : Algo Answer A)
    (pay : Online.Log → A → ℝ) (unit : ∀ l a, pay l a ∈ Set.Icc (0:ℝ) 1)
    (b : ℝ) (pos : 0 ≤ b) (l : Online.Log) (old : Old h (Online.raw l))
    (clear : ∀ a, Fresh h a → Fresh l a)
    (ok : ∀ t a, p.replay (Online.raw l ++ t) = some a → Old h (Online.raw l ++ t) →
      ∀ u, (∀ k, Fresh h k → Fresh u k) → pay u a ≤ b) :
    (scope .raw p).expect l pay ≤ b + Reference.maxCalls p * rate h := by
  have nonneg : 0 ≤ rate h := by unfold rate; positivity
  induction p generalizing l with
  | done a =>
    simp only [scope,Algo.expect,Reference.maxCalls,Nat.cast_zero,zero_mul,add_zero]
    exact ok [] a rfl (by simpa) l clear
  | query k next ih =>
    let n := univ.sup fun y => Reference.maxCalls (next y)
    have le (y) : Reference.maxCalls (next y) ≤ n :=
      worst (fun y => Reference.maxCalls (next y)) y
    rw [scope,Algo.expect,← Outer.Family.lookup,Reference.maxCalls,Nat.cast_add,
      Nat.cast_one,add_mul,one_mul,add_comm (rate h),← add_assoc]
    cases hit : (slice l Online.Context.raw).lookup k with
    | some y =>
      refine le_trans (ih y l old clear ?_) (le_trans ?_ (le_add_of_nonneg_right nonneg))
      · intro t a run
        apply ok t a
        rw [Algo.replay,Log.lookup_append,show (Online.raw l).lookup k = some y from hit]
        exact run
      exact add_le_add_right (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (le y)) nonneg) _
    | none =>
      have count : (𝔼 y : Digest × Digest, if y.1 ∈ known h then (1:ℝ) else 0) = rate h := by
        rw [Chain.firstHalf,FiatShamir.Blake3.stateSize,Nat.cast_pow,Nat.cast_ofNat,rate]
      change _ ≤ b + (n : ℝ) * rate h + rate h
      conv_rhs => rhs; rw [← count]
      rw [← Fintype.expect_const (ι := Digest × Digest) (b + (n:ℝ) * rate h),
        ← expect_add_distrib]
      apply expect_le_expect
      intro y _
      split
      · exact (boundedDraws _ _ pay unit).1.2.trans (le_add_of_nonneg_left (by positivity))
      rename_i miss
      rw [add_zero]
      let l' : Online.Log := l ++ [⟨⟨.raw,k⟩,y⟩]
      have same : Online.raw l' = Online.raw l ++ [⟨k,y⟩] := Outer.Family.same l y
      refine le_trans (ih y l' ?_ ?_ ?_)
        (add_le_add_right (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (le y)) nonneg) _)
      · rw [same]
        intro e mem seen
        rcases List.mem_append.mp mem with past | last
        · exact old _ past seen
        · obtain rfl := List.mem_singleton.mp last
          exact (miss seen).elim
      · intro a good e mem
        rcases List.mem_append.mp mem with past | last
        · exact clear a good _ past
        · obtain rfl := List.mem_singleton.mp last
          exact nofun
      · intro t a run
        rw [same,List.append_assoc] at run ⊢
        apply ok _ a
        rw [Algo.replay,Log.lookup_append,show (Online.raw l).lookup k = none from hit]
        simpa [Log.lookup] using run

variable (x : Security.Public) (d : Digest) (w : Composition.Word)

def named (l : Online.Log) (t : FirstTree) : ℝ :=
  if Fresh l (Reference.stamp x ⟨d,t.digest⟩) then 0 else 1

private theorem one :
    (firstTree w).expect h (named x d) ≤
      (if ∀ i, blocks w ⟨0,by decide⟩ i ∈ pool h then (1:ℝ) else 0) +
      2^23 * rate h := by
  refine le_trans (hits h (build w) (named x d) (by
    intro l a; unfold named; split <;> simp)
    (if ∀ i, blocks w ⟨0,by decide⟩ i ∈ pool h then (1:ℝ) else 0) (by split <;> simp)
    h (fun _ mem _ => mem) (fun _ a => a) ?_) ?_
  · intro t tree run old l clear
    unfold named
    split
    · split <;> simp
    rename_i bad
    have used : tree.digest ∈ known h := by
      by_contra miss
      exact bad (clear _ (fresh h _ miss))
    exact le_of_eq (ite_eq_left (guessed h old w tree used run)).symm
  · have le : (Reference.maxCalls (build w) : ℝ) ≤ 2^23 := by exact_mod_cast cost w
    exact add_le_add_right (mul_le_mul_of_nonneg_right le (by unfold rate; positivity)) _

theorem bound (cap : h.length ≤ 2^63) :
    (𝔼 m, (firstTree (w + scatter m)).expect h (named x d)) ≤ 1 / 2^128 := by
  refine le_trans (expect_le_expect fun m _ => one h x d (w + scatter m)) ?_
  rw [expect_add_distrib,Fintype.expect_const]
  refine (add_le_add_left (entropy w _ _) _).trans ?_
  have pk : ((pool h).card : ℝ) ≤ 2^63 := by exact_mod_cast (poolSize h).trans cap
  have kk : ((known h).card : ℝ) ≤ 3*2^63 := by
    exact_mod_cast (knownSize h).trans (Nat.mul_le_mul_left _ cap)
  unfold rate
  refine le_trans (b := ((2:ℝ)^63)^4 / 2^384 + 2^23 * ((3*2^63) / 2^256)) ?_ (by rw [show (384:ℕ) = 256 + 128 by decide,pow_add]; norm_num)
  gcongr

end Review.Root
