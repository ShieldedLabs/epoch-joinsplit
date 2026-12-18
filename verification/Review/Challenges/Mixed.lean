import Review.Challenges.FieldGame

/-! Randomized observations of a commitment cache. Fixing the private
coins must leave a bounded adaptive algorithm on the shared raw log.
The law holds simultaneously for every possible starting log. -/
noncomputable section
namespace Review.Fields
open Drift Ironwood Boundary Outer Binary Folding OuterProof
open Privacy.RS Privacy.RS.Concrete Finset
open FiatShamir.Blake3 (Digest)
open scoped Classical BigOperators
set_option synthInstance.maxSize 5000
set_option maxRecDepth 6500
set_option maxHeartbeats 1500000
open Commitment Reference
open FiatShamir.Blake3 (Answer)

def Mixed (q : ℕ) (score : History → ℝ) :=
  ∃ (s : Post.Space) (run : s.carrier → Algo Answer Bool),
    (∀ u, maxCalls (run u) ≤ q) ∧
    ∀ r, score r = 𝔼 u, (run u).expect r fun _ yes => if yes then 1 else 0

namespace Mixed
variable {q : ℕ}

theorem refuse : Mixed q (fun _ => 0) := by
  refine ⟨{carrier := Unit},fun _ => .done false,fun _ => Nat.zero_le _,?_⟩
  intro r
  simp [Algo.expect]

theorem average {I : Type} [Fintype I] {f : I → History → ℝ}
    (ok : ∀ i, Mixed q (f i)) : Mixed q (fun r => 𝔼 i, f i r) := by
  cases isEmpty_or_nonempty I with
  | inl empty => simpa using (refuse (q := q))
  | inr ne =>
    choose s run cap law using ok
    refine ⟨{carrier := I × (∀ i, (s i).carrier)},fun u => run u.1 (u.2 u.1),
      fun u => cap _ _,?_⟩
    intro r
    dsimp only
    rw [← univ_product_univ,expect_product]
    apply expect_congr rfl
    intro i _
    rw [law]
    exact (Tests.Bound.marginal (D := fun j => (s j).carrier) i
      (fun u => (run i u).expect r fun _ yes => if yes then 1 else 0)).symm

theorem search {I A : Type} {m : ℕ} [NeZero m] [Fintype A]
    (ids : List I) (pay : SearchTape I m A → History → ℝ)
    (ok : ∀ t, Mixed q (pay t)) :
    Mixed q (fun r => SearchTape.draw ids (fun t => pay t r) (fun _ => 0)) := by
  induction ids generalizing pay with
  | nil => exact refuse
  | cons i ids ih =>
    simp only [SearchTape.draw]
    apply average
    intro b
    split
    · apply ok
    apply average
    intro y
    exact ih _ (fun _ => ok _)

theorem stage {s : Schedule} (ids : List (Nonce s.shape)) (n : ℕ)
    (pay : Jobs s n → History → ℝ) (ok : ∀ u, Mixed q (pay u)) :
    Mixed q (fun r => work ids n fun u => pay u r) := by
  induction n with
  | zero => apply ok
  | succ n ih =>
    apply search
    intro j
    exact ih _ (fun _ => ok _)

theorem link {s t : Schedule} (ids : List Link.Trial) (nonces : List (Nonce t.shape))
    (x : State F s.shape 0)
    (pay : Link.Tape → Sampling s → MixTape s x → Attempts t → History → ℝ)
    (ok : ∀ a b c d, Mixed q (pay a b c d)) :
    Mixed q (fun r => linkWork ids nonces x fun a b c d => pay a b c d r) := by
  unfold linkWork
  split
  · apply average
    intro a
    apply search
    intro b
    apply search
    intro c
    apply stage
    exact ok a b c
  exact refuse

theorem terminal (ids : List Link.Trial) (x : State F S₃.shape 0)
    (pay : Link.Tape → Sampling S₃ → History → ℝ)
    (ok : ∀ a b, Mixed q (pay a b)) :
    Mixed q (fun r => endWork ids x fun a b => pay a b r) := by
  unfold endWork
  split
  · apply average
    intro a
    apply search
    exact ok a
  exact refuse

end Mixed

theorem watchMixed (o : Query.Sender) (c : Concrete.Claim) (z : Query.Draws Query.OOD.count)
    (ids : Trials) (publicInput : Security.Public) (id : Digest) (l : Online.Log)
    (observe : Outcome → Algo Online.Oracle Bool) {q : ℕ} (cap : ∀ y, maxCalls (observe y) ≤ q)
    (d : Concrete.View) (a : Tree 20) (b : Tree 18) (e : Tree 17) :
    Mixed q (watch o c z ids publicInput id l observe d a b e) := by
  simp only [watch_split,publicWork]
  apply Mixed.stage
  intro u
  apply Mixed.link
  intro aux i f v
  apply Mixed.link
  intro aux' j g w
  apply Mixed.terminal
  intro aux'' k
  exact ⟨_,_,fun _ => (Post.budget _ _ _).trans (cap _),fun _ => rfl⟩

end Review.Fields
