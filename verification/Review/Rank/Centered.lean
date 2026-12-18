import Review.Rank.Guard
import Review.Outer.HiddenQueries

/-! Subtract the observation when the proof is withheld. The difference
vanishes on ineligible positions. On eligible positions apply privacy
twice, once for the release and once for the observer after refusal. -/
noncomputable section
namespace Review.Fields.Guard
open Drift Ironwood Boundary Outer Binary Folding OuterProof
open Privacy.RS Privacy.RS.Concrete Finset
open FiatShamir.Blake3 (Digest)
open scoped Classical BigOperators
set_option synthInstance.maxSize 5000
set_option maxRecDepth 4000
set_option maxHeartbeats 650000
open Composition
attribute [local irreducible] Finset.expect

local instance {n k : ℕ} : Nonempty (Weights F n k) := by
  cases n <;> simp only [Weights] <;> infer_instance

private theorem subtract {a b c d ε : ℝ} (h : |a - b| ≤ ε) (k : |c - d| ≤ ε) :
    |(a - c) - (b - d)| ≤ ε + ε := by
  rw [sub_sub_sub_comm]
  exact (abs_sub _ _).trans (add_le_add h k)

variable (c : Concrete.Claim) (w : Word) (x : Security.Public)
  (after : Digest → Option Outcome → Algo Online.Oracle Bool)

def guarded (id : Digest) (p : Option Outcome) := after id (release p)
def withheld (id : Digest) (_ : Option Outcome) := after id none

private def score (id : Digest) (o : Query.Sender) :=
  𝔼 m, 𝔼 z, fieldGame o z (w + scatter m) full x id []
    (fun p => after id (some p)) (fun _ _ => c)

private def center (id : Digest) (o : Query.Sender) :=
  if o.FullRank then
    simulate o c full x id [] (fun p => guarded after id (some p)) -
    simulate o c full x id [] (fun _ => after id none)
  else 0

variable (valid : ∀ m, c.claim.holds (w + scatter m))
  (cap : ∀ id p, Reference.maxCalls (after id p) ≤ 2^63)

include valid cap in
private theorem conditional (id : Digest) (k : Controls) :
    |(𝔼 y, (score c w x (guarded after) id (k.sender y) -
      score c w x (withheld after) id (k.sender y))) -
      (𝔼 y, center c x after id (k.sender y))| ≤ 3270 / 2^128 := by
  by_cases ok : Query.Sender.Eligible k.samples
  · let ε := fun y => 1 / (2:ℝ)^128 + loss (k.sender y) c
    have small : (𝔼 y, ε y) ≤ 1635 / 2^128 := by
      unfold ε
      rw [expect_add_distrib,Fintype.expect_const]
      exact (add_le_add_right (Tests.regular k c ok) _).trans (by norm_num)
    refine (OuterProof.average _ _ (fun y => ε y + ε y) ?_).trans ?_
    · intro y
      rw [center,ite_eq_left (show (k.sender y).FullRank from ok)]
      exact subtract
        (fieldPrivacy _ c w full x id [] _ valid rfl (fun p => cap id (release (some p))))
        (fieldPrivacy _ c w full x id [] _ valid rfl (fun _ => cap id none))
    rw [expect_add_distrib]
    exact (add_le_add small small).trans (by norm_num)
  have zero (y) : score c w x (guarded after) id (k.sender y) -
      score c w x (withheld after) id (k.sender y) = center c x after id (k.sender y) := by
    have bad : ¬(k.sender y).FullRank := ok
    unfold score guarded withheld
    simp only [fun z w => refused (k.sender y) c z (after id) bad w x id,sub_self,center,ite_eq_right bad]
  simp only [zero,sub_self,abs_zero]
  norm_num

variable (parent : Privacy.Trees.Parent) (L : Layout) (I : Circuit) (reply : Response × F × F)

private def mean :=
  𝔼 id, 𝔼 s, 𝔼 y, score c w x after id ((controls parent s).sender y)

private theorem approximation :
    |attempt w x after L I reply - mean (publicClaim L I reply) w x after parent| ≤
      255 / 2^128 := by
  have h := recoveryFieldBound parent L I (.done ()) (fun _ => x)
    (fun _ m => w + scatter m) (fun _ _ _ _ => reply) (fun _ => after)
  simp only [Algo.expect,Reference.maxCalls,Nat.cast_zero,zero_div,add_zero] at h
  rw [reorder] at h
  exact h

private theorem baseline :
    attempt w x (withheld after) L I reply =
    𝔼 id, (after id none).expect [] (fun _ yes => if yes then 1 else 0) := by
  simp only [attempt,session,realView,withheld,Algo.expect,hiddenQueries,Fintype.expect_const]

private def reference :=
  𝔼 id, 𝔼 s, 𝔼 y, center c x after id ((controls parent s).sender y)

include cap in
private theorem centered
    (ok : ∀ m, (publicClaim L I reply).claim.holds (w + scatter m)) :
    |(attempt w x (guarded after) L I reply -
        𝔼 id, (after id none).expect [] (fun _ yes => if yes then 1 else 0)) -
      reference (publicClaim L I reply) x after parent| ≤ 3780 / 2^128 := by
  rw [← baseline w x after L I reply]
  have h := subtract (approximation w x (guarded after) parent L I reply)
    (approximation w x (withheld after) parent L I reply)
  refine (abs_sub_le _ _ _).trans ((add_le_add h (show _ ≤ 3270 / (2:ℝ)^128 from ?_)).trans (by norm_num))
  unfold mean reference
  conv_lhs => arg 1; lhs; simp only [← expect_sub_distrib]
  refine (OuterProof.average _ _ (fun _ => _) ?_).trans (Fintype.expect_const _).le
  intro id
  refine (OuterProof.average _ _ (fun _ => _) ?_).trans (Fintype.expect_const _).le
  intro s
  exact conditional _ _ _ _ ok cap id (controls parent s)

private theorem validDummy (ok : ∀ m, c.claim.holds (w + scatter m)) :
    ∀ m, c.claim.holds (c.dummy + scatter m) := by
  intro m
  have win := (Equation.claim_iff _ _).mp (ok m)
  have start := (Equation.claim_iff _ _).mp (ok 0)
  rw [map_zero,add_zero] at start
  apply (Equation.claim_iff _ _).mpr
  unfold Outer.Equation.holds at start win ⊢
  rw [map_add,c.solves _ start]
  rw [map_add,start] at win
  exact win

include cap in
theorem privacy (ok : ∀ m, (publicClaim L I reply).claim.holds (w + scatter m)) :
    |attempt w x (guarded after) L I reply -
      attempt (publicClaim L I reply).dummy x (guarded after) L I reply| ≤ 7560 / 2^128 := by
  let p : Privacy.Trees.Parent := fun a _ => a
  have real := centered w x after cap p L I reply ok
  have sim := centered _ x after cap p L I reply (validDummy _ _ ok)
  rw [abs_sub_comm] at sim
  have h := (abs_sub_le _ _ _).trans (add_le_add real sim)
  rw [sub_sub_sub_cancel_right] at h
  exact h.trans (by norm_num)

end Review.Fields.Guard
