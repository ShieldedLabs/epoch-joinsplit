module

public import Drift.FiatShamir.Proofs.Compression
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Tactic.Linarith

/-!
A digest mentioned in an input must already have a producer, or remain
unexplained forever. We need this for the chaining value and both halves
of the block. The same event protects every root, including failed attempts.
-/

@[expose] public section
noncomputable section
namespace Ironwood.Commitment
open Drift FiatShamir.Blake3
open scoped Classical BigOperators

abbrev Key := Digest × Input
abbrev History := Log Answer

/-- Drift's chain guard already covers the chaining value and previous outputs. -/
def halves (h : History) (k : Key) : Finset Digest :=
  (k.2.1.1 :: k.2.1.2 :: (h.map fun e => e.input.2.1.1) ++
    (h.map fun e => e.input.2.1.2)).toFinset

def hit (h : History) (e : Entry Answer) := e.output.1 ∈ halves h e.input

def Safe (iv : Digest) (l : History) := ¬ Chain.failed iv hit l

/-- One charge for the entire raw compression log, counting distinct keys. -/
def cost (l : History) : ℝ :=
  let q := (l.length : ℝ)
  2 * (q * (q + 1)) / 2^256

private theorem extra (h : History) (k : Key) :
    (𝔼 a : Digest × Digest, if a.1 ∈ halves h k then (1 : ℝ) else 0) ≤
      Chain.bound (D := Digest) (h.length + 1) - Chain.bound (D := Digest) h.length := by
  rw [Chain.firstHalf, Chain.bound, Chain.bound, ← sub_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have size : (halves h k).card ≤ h.length + h.length + 2 :=
    (List.toFinset_card_le _).trans (by simp)
  have b : ((halves h k).card : ℝ) ≤ (h.length : ℝ) + h.length + 2 := by exact_mod_cast size
  push_cast
  linarith

theorem guard_drift (iv : Digest) :
    HasDrift (fun l => if Safe iv l then 0 else 1) cost := by
  let f (l : History) := Chain.bound (D := Digest) l.length
  have drift := Chain.guarded iv hit (φ := fun _ => 0) (f := f) (fun _ => le_rfl)
    (by
      intro h _ _ k _
      simp only [f, List.length_append, List.length_singleton, Fintype.expect_const]
      exact sub_nonneg.mp (le_trans (by apply Finset.expect_nonneg; intros; split <;> simp)
        (extra h k)))
    (by
      intro h _ _ k _
      simp only [hit, f, List.length_append, List.length_singleton,
        Finset.expect_sub_distrib, Fintype.expect_const]
      rw [zero_sub, sub_le_iff_le_add, neg_add_eq_sub]
      refine le_trans ?_ (extra h k)
      apply Finset.expect_le_expect
      intro a _
      by_cases ha : a.1 ∈ halves h k <;> simp [ha])
  have eq (l : History) : cost l = f l + Chain.bound (D := Digest) l.length := by
    dsimp only [cost, f, Chain.bound]
    rw [stateSize]
    rw [Nat.cast_pow, Nat.cast_ofNat, two_mul, add_div]
  have flip (l : History) : (if Safe iv l then (0 : ℝ) else 1) =
      if Chain.failed iv hit l then 1 else 0 := by
    by_cases h : Chain.failed iv hit l <;> simp [Safe,h]
  rw [funext eq]
  simp only [flip]
  exact drift

theorem failure {X : Type} (iv : Digest) (p : Algo Answer X) :
    p.prob (fun l _ => ¬ Safe iv l) ≤ p.expect [] (fun l _ => cost l) := by
  have nil : Safe iv [] := by simp [Safe,Chain.failed]
  have zero : cost [] = 0 := by simp [cost]
  have h := driftBound (guard_drift iv) p
  simp only [nil,ite_true,zero_add,zero,sub_zero] at h
  refine le_trans (p.expect_mono _ _ _ ?_) h
  intro l _
  by_cases ok : Safe iv l <;> simp [ok]

/-- The extractor's partial inverse. An absent producer is an erasure. -/
def producer (h : History) : Digest → Option Key :=
  List.reverseRec (motive := fun _ => Digest → Option Key) (fun _ => none)
    (fun _ e prev d => if d = e.output.1 then some e.input else prev d) h

def Mentions (k : Key) (d : Digest) : Prop :=
  d = k.1 ∨ d = k.2.1.1 ∨ d = k.2.1.2

/-- Any explanation available at verification was already available at the cut. -/
def Fixed (h l : History) (d : Digest) : Prop :=
  ∀ e ∈ l, e.output.1 = d → producer h d = some e.input

variable {iv d : Digest} {h l : History} {e : Entry Answer}

theorem Safe.split (ok : Safe iv (h ++ [e])) :
    Safe iv h ∧ e.output.1 ∉ Chain.avoid iv h e.input.1 ∧ ¬ hit h e := by
  simpa only [Safe, Chain.failed_append, not_or] using ok

theorem Safe.here (ok : Safe iv h) : ∀ a ∈ h, producer h a.output.1 = some a.input := by
  induction h using List.reverseRecOn with
  | nil => simp
  | append_singleton h e ih =>
    obtain ⟨prior,fresh,_⟩ := ok.split
    intro a ha
    rcases List.mem_append.mp ha with old | now
    · have ne : a.output.1 ≠ e.output.1 := by
        intro eq
        apply fresh
        simp [Chain.avoid]
        grind
      simpa [producer, ne] using ih prior a old
    · obtain rfl := List.mem_singleton.mp now
      simp [producer]

private theorem Safe.fresh (ok : Safe iv (h ++ [e])) (a : Entry Answer)
    (mem : a ∈ h ∨ a = e) (ref : Mentions a.input d) : e.output.1 ≠ d := by
  obtain ⟨_,state,block⟩ := ok.split
  rintro rfl
  simp [Chain.avoid] at state
  simp [hit, halves] at block
  unfold Mentions at ref
  grind

private theorem Safe.extend {t : History} (ok : Safe iv (l ++ t)) (a : Entry Answer)
    (mem : a ∈ l) (ref : Mentions a.input d)
    (base : Safe iv l → Fixed h l d) : Fixed h (l ++ t) d := by
  induction t using List.reverseRecOn with
  | nil => simp only [List.append_nil] at ok ⊢; exact base ok
  | append_singleton t e ih =>
    rw [← List.append_assoc] at ok ⊢
    intro b hb eq
    rcases List.mem_append.mp hb with old | now
    · exact ih ok.split.1 b old eq
    · obtain rfl := List.mem_singleton.mp now
      exact (ok.fresh a (.inl (List.mem_append_left _ mem)) ref eq).elim

/-- Cut immediately before the first answer to the input mentioning the root. -/
theorem Safe.pin {t : History} (ok : Safe iv (h ++ [e] ++ t))
    (ref : Mentions e.input d) : Fixed h (h ++ [e] ++ t) d := by
  apply ok.extend e (by simp) ref
  intro prior a ha eq
  rcases List.mem_append.mp ha with old | now
  · rw [← eq]
    exact prior.split.1.here a old
  · obtain rfl := List.mem_singleton.mp now
    exact (prior.fresh a (.inr rfl) ref eq).elim

theorem producer_mem {k : Key} (read : producer h d = some k) :
    ∃ a ∈ h, a.input = k ∧ a.output.1 = d := by
  induction h using List.reverseRecOn with
  | nil => simp [producer] at read
  | append_singleton h e ih =>
    by_cases eq : d = e.output.1
    · exact ⟨e, by simp, by simpa [producer, eq] using read, eq.symm⟩
    · obtain ⟨a,mem,rfl,out⟩ := ih (by simpa [producer, eq] using read)
      exact ⟨a, List.mem_append_left _ mem, rfl, out⟩

/-- A fixed digest has exactly the same producer at both cuts, even on a miss. -/
theorem Fixed.producer_eq (fixed : Fixed h l d) (ok : Safe iv l)
    (cut : h <+: l) : producer h d = producer l d := by
  cases avail : producer l d with
  | some k =>
    obtain ⟨a,mem,rfl,eq⟩ := producer_mem avail
    exact fixed a mem eq
  | none =>
    cases old : producer h d with
    | none => rfl
    | some k =>
      obtain ⟨a,mem,_,eq⟩ := producer_mem old
      have found := ok.here a (cut.subset mem)
      rw [eq,avail] at found
      contradiction

theorem Safe.follow {k : Key} (ok : Safe iv l) (cut : h <+: l)
    (read : producer h d = some k) : ∀ x, Mentions k x → Fixed h l x := by
  obtain ⟨b,mem,rfl,_⟩ := producer_mem read
  obtain ⟨t,rfl⟩ := cut
  intro x ref
  apply ok.extend b mem ref
  intro prior c hc eq
  rw [← eq]
  exact prior.here c hc

def compress (k : Key) : Algo Answer Digest :=
  .query k fun out => .done out.1

/-- Peel one verified compression. The same cut works recursively for
    either child of a parent and for the previous state of a leaf. -/
theorem Fixed.peel {k : Key} (fixed : Fixed h l d) (ok : Safe iv l)
    (cut : h <+: l) (run : (compress k).replay l = some d) :
    producer h d = some k ∧ ∀ x, Mentions k x → Fixed h l x := by
  simp only [compress, Algo.replay, Option.bind_eq_some_iff, Option.some.injEq] at run
  obtain ⟨a,look,eq⟩ := run
  have read := fixed _ (Log.mem_of_lookup look) eq
  exact ⟨read, ok.follow cut read⟩

end Ironwood.Commitment
