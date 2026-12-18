import Review.Guard

/-! A position refusal affects honest availability. Charge exactly the
uniform rank failure probability in addition to the sender's existing
bound. The bridge may still depend on the stamp and entry evaluations. -/
noncomputable section
namespace Review.Fields.Guard
open DriftLab Ironwood Boundary Outer Binary Folding OuterProof
open Privacy.RS Privacy.RS.Concrete Finset
open FiatShamir.Blake3 (Digest)
open scoped Classical BigOperators
set_option synthInstance.maxSize 5000
set_option maxRecDepth 4000
set_option maxHeartbeats 650000
open Query Commitment
attribute [local irreducible] Finset.expect
open Composition
local instance {n k : ℕ} : Nonempty (Weights F n k) := by
  cases n <;> simp only [Weights] <;> infer_instance

variable {b : ℝ}

theorem oracle_le {A : Type} (p : Algo FiatShamir.Blake3.Answer A)
    (h : History) (f : History → A → ℝ) (ok : ∀ r a, f r a ≤ b) :
    p.expect h f ≤ b := by
  induction p generalizing h with
  | done => apply ok
  | query i next ih =>
    rw [Algo.expect]
    split
    · apply ih
    exact expect_le univ_nonempty fun x _ => ih x _

private theorem search_le {I A : Type} [Fintype A] [Nonempty A] {m : ℕ} [NeZero m]
    (nonneg : 0 ≤ b) (ids : List I) (pay : SearchTape I m A → ℝ) (ok : ∀ t, pay t ≤ b) :
    SearchTape.draw ids pay (fun _ => 0) ≤ b := by
  induction ids generalizing pay with
  | nil => exact nonneg
  | cons i ids ih =>
    rw [SearchTape.draw]
    apply expect_le univ_nonempty
    intro j _
    split
    · apply ok
    exact expect_le univ_nonempty fun _ _ => ih _ (fun _ => ok _)

private theorem work_le {s : Schedule} (nonneg : 0 ≤ b) (ids : List (Nonce s.shape)) (n : ℕ)
    (pay : Jobs s n → ℝ) (ok : ∀ u, pay u ≤ b) : work ids n pay ≤ b := by
  induction n with
  | zero => apply ok
  | succ n ih =>
    rw [work]
    apply search_le nonneg
    exact fun _ => ih _ (fun _ => ok _)

private theorem link_le {s t : Schedule} [Nonempty (Sample s)] (nonneg : 0 ≤ b) (ids : List Link.Trial)
    (nonces : List (Nonce t.shape)) (x : State F s.shape 0)
    (pay : Link.Tape → Sampling s → MixTape s x → Attempts t → ℝ)
    (ok : ∀ a i f v, pay a i f v ≤ b) : linkWork ids nonces x pay ≤ b := by
  unfold linkWork
  split
  · apply expect_le univ_nonempty; intro aux _
    apply search_le nonneg; intro i
    apply search_le nonneg; intro f
    exact work_le nonneg _ _ _ (ok aux i f)
  exact nonneg

/-- A bound depending only on the public position test holds through
all outer work searches, including exhaustion and refusal. -/
theorem watch_le (o : Query.Sender) (c : Concrete.Claim) (z : Draws OOD.count)
    (x : Security.Public) (id : Digest) (h : Online.Log) (observe : Outcome → Algo Online.Oracle Bool)
    (d : Concrete.View) (a : Tree 20) (mid : Tree 18) (e : Tree 17) (r : History)
    (nn : 0 ≤ b)
    (ok : ∀ p : Outcome, (Allowed p.2.stages ↔ o.FullRank) → ∀ l coin,
      ((Post.run (observe p) coin l).expect r fun _ yes => if yes then 1 else 0) ≤ b) :
    watch o c z full x id h observe d a mid e r ≤ b := by
  unfold watch publicWork
  dsimp only
  apply work_le nn; intro u
  apply link_le nn; intro aux i f v
  apply link_le nn; intro aux' j g r
  unfold endWork
  split
  swap; · exact nn
  apply expect_le univ_nonempty; intro aux'' _
  apply search_le nn; intro k
  apply expect_le univ_nonempty; intro coin _
  apply ok
  exact allowed_iff _ _ _ _ _ _ _ _ _ _

private def denied (p : Outcome) := decide (¬ Allowed p.2.stages)

private theorem charges (o : Query.Sender) (z : Draws OOD.count) (w : Word)
    (x : Security.Public) (id : Digest) (h : Online.Log) (bridge : Bridge) :
    fieldGame o z w full x id h (fun p => .done (denied p)) bridge ≤ Tests.miss o.FullRank := by
  have nn : 0 ≤ Tests.miss o.FullRank := by unfold Tests.miss; split <;> simp
  unfold fieldGame
  dsimp only
  apply oracle_le; intro r₁ a
  apply oracle_le; intro r₂ b
  apply oracle_le; intro r₃ e
  apply watch_le _ _ _ _ _ _ _ _ _ _ _ _ nn
  intro p eq l coin
  simp only [Post.run,Algo.expect,denied,decide_eq_true_eq]
  rw [eq]
  by_cases ok : o.FullRank <;> simp [Tests.miss,ok]

variable (w : Word) (x : Security.Public) (h : Online.Log) (bridge : Bridge)

def rejected (_ : Online.Log) (out : Option Outcome) : ℝ :=
  if (release out).isSome then 0 else 1

private theorem rankLoss (id : Digest) :
    (𝔼 m, 𝔼 α, seen (prove full w (fun a p => mixed m α w (bridge a p)) x id) h
      (fun l z => rejected l (some z))) ≤ Tests.positionLoss := by
  let parent : Privacy.Trees.Parent := fun a _ => a
  have law := publicLaw parent bridge w full x id h (fun p => .done (denied p))
  have eq (p : Outcome) (l : Online.Log) :
      rejected l (some p) = if denied p then 1 else 0 := by
    by_cases ok : Allowed p.2.stages <;> simp [denied,rejected,release,ok]
  simp only [eq,Algo.expect] at law ⊢
  rw [law]
  rw [Tests.positionLoss_eq]
  apply expect_le_expect
  intro s _
  apply expect_le univ_nonempty
  intro y _
  apply expect_le univ_nonempty
  exact fun z _ => charges ((controls parent s).sender y) z w x id h bridge

theorem availability :
    (𝔼 m, 𝔼 α, 𝔼 id,
      (prove full w (fun a p => mixed m α w (bridge a p)) x id).run.expect h rejected) ≤
      255 / 2^128 + (h.length : ℝ) / 2^256 + Tests.positionLoss := by
  let loss := fun m α id => seen (prove full w (fun a p => mixed m α w (bridge a p)) x id) h
    (fun l z => rejected l (some z))
  have pos : (𝔼 m, 𝔼 α, 𝔼 id, loss m α id) ≤ Tests.positionLoss := by
    refine le_trans ?_ (expect_le univ_nonempty fun id _ => rankLoss w x h bridge id)
    conv_rhs => rw [expect_comm]
    apply expect_le_expect
    intro m _
    rw [expect_comm]
  refine le_trans ?_ (add_le_add_right pos _)
  rw [← Fintype.expect_const (ι := Masks) (255 / (2:ℝ)^128 + _),← expect_add_distrib]
  apply expect_le_expect
  intro m _
  rw [← Fintype.expect_const (ι := F) (255 / (2:ℝ)^128 + _),← expect_add_distrib]
  apply expect_le_expect
  intro α _
  exact sub_le_iff_le_add.mp (abs_le.mp (observerAt w (fun a p => mixed m α w (bridge a p)) x h
    (fun _ => rejected) (by intros; unfold rejected; split <;> simp))).2

end Review.Fields.Guard
