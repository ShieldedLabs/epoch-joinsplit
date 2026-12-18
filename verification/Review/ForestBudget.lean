import Review.Forest

/-! Bound all queries in the simulated trees and the post-observation
scan independently of the disclosure plan. -/
noncomputable section
namespace Review.Forest
open DriftLab Binary Ironwood Commitment Inner Privacy.RS Boundary.Reference Finset
open FiatShamir.Blake3 (Digest Block Answer)
open Review.OuterProof
open scoped Classical BigOperators
set_option maxRecDepth 6000
set_option synthInstance.maxSize 5000
set_option maxHeartbeats 900000

private theorem calls {Q A B : Type} {O : Q → Type} [∀ k, Fintype (O k)]
    (p : Algo O A) (f : A → Algo O B)
    {a b : ℕ} (init : maxCalls p ≤ a) (rest : ∀ x, maxCalls (f x) ≤ b) :
    maxCalls (p.bind f) ≤ a + b := by
  induction p generalizing a with
  | done => exact (rest _).trans (Nat.le_add_left _ _)
  | query k next ih =>
    rw [Algo.bind,maxCalls,add_comm 1]
    rw [maxCalls,add_comm 1] at init
    refine le_trans (Nat.add_le_add_right (Finset.sup_le (a := a-1+b) ?_) 1) (by omega)
    intro x hx
    apply ih x
    have := le_sup (f := fun i => maxCalls (next i)) hx
    omega

private theorem hashing (iv : Digest) (c : BitVec 64) (n : ℕ) (last : Bool)
    (b : Fin n → Block) : maxCalls (Blocks.hash Leaf.flags iv c n last b) ≤ n := by
  induction n generalizing last with
  | zero => exact le_rfl
  | succ n ih =>
    rw [Blocks.hash]
    refine calls _ _ (ih _ _) (fun _ => ?_)
    simp [compress,maxCalls]

private theorem buildBound (leaf : ℕ → Algo Answer Digest) (n i b : ℕ)
    (cap : ∀ j, maxCalls (leaf j) ≤ b) :
    maxCalls (Tree.build LaneCodec.iv leaf n i) ≤ (b+1)*2^n-1 := by
  induction n generalizing i with
  | zero =>
    rw [Tree.build,pow_zero,mul_one,Nat.add_sub_cancel]
    refine calls (b := 0) _ _ (cap _) ?_
    intro _
    exact le_rfl
  | succ n ih =>
    rw [Tree.build,pow_succ]
    have pos : 0 < (b+1) * 2^n := by positivity
    refine (calls _ _ (ih i) (b := (b+1)*2^n) ?_).trans (by rw [← mul_assoc]; omega)
    intro l
    refine (calls _ _ (ih _) (b := 1) ?_).trans (by omega)
    intro r
    simp [compress,Algo.bind,maxCalls]

variable {Y : Type} [AddCommGroup Y] [Module F Y] {view : Composition.Word →ₗ[F] Y}
  {d b : ℕ} (s : Stage view d b) (p : Tape Y)

private theorem treeBound (x : Composition.Word) (fmt : Layout (Cube b F)) (z : Hidden s → Block) :
    maxCalls (simTree s x fmt z) ≤ (fmt.blocks+1)*2^d-1 := by
  apply buildBound
  intro j
  unfold simLeaf
  split
  · split
    · exact hashing _ _ _ _ _
    · exact Nat.zero_le _
  · exact Nat.zero_le _

def Limited (q : ℕ) (D : Observe Y) := ∀ y a b c, maxCalls (D y a b c) ≤ q

theorem simBound (x : Composition.Word) (D : Observe Y) {q : ℕ} (cap : Limited q D)
    (z : Index p → Block) : maxCalls (simulate p x D z) ≤ q + 2^23 := by
  have a := treeBound p.first x LaneCodec.first (fun i => z (.inl i))
  have b := treeBound p.middle x LaneCodec.second (fun i => z (.inr (.inl i)))
  have c := treeBound p.last x LaneCodec.third (fun i => z (.inr (.inr i)))
  unfold simulate
  refine (calls _ _ a (fun _ => calls _ _ b (fun _ => calls _ _ c (fun _ => cap ..)))).trans ?_
  change 5242879 + (1310719 + (1179647 + q)) ≤ q + 2^23
  omega

private theorem countHidden : Fintype.card (Hidden s) ≤ 2^d := by
  simpa only [Fintype.card_fin] using Fintype.card_le_of_injective
    (fun i : Hidden s => i.val) Subtype.val_injective

theorem extra : (leaves p).extra ≤ 2^23 := by
  unfold Raw.Leaves.extra
  rw [Fintype.sum_sum_type,Fintype.sum_sum_type]
  simp only [leaves,sum_const,card_univ,smul_eq_mul]
  have h₁ := countHidden p.first
  have h₂ := countHidden p.middle
  have := countHidden p.last
  omega

end Review.Forest
