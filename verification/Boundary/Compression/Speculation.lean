import Boundary.Compression.EntryBytes
import Boundary.Compression.Recovery

/-! Deferred sampling with a single compression table. An ideal answer
replaces exactly its coordinates in the table. The displaced random bits
are discarded. Every other bit, including bits of the same raw reply,
is retained. The first-answer history takes precedence over any patch. -/
noncomputable section
namespace Ironwood.Boundary.Speculation
open Drift Ironwood.Security FieldStream
open scoped Classical BigOperators
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 4096

abbrev RawLog := Drift.Log Raw.O
abbrev Tape := Channel.Table

theorem extends_log {X : Type} (t : Tape) (g : Algo Raw.O X) (h : RawLog) :
    h <+: (Drift.Table.play t g h).1 := by
  induction g generalizing h with
  | done => exact List.prefix_refl _
  | query k next ih =>
    rw [Drift.Table.play]
    split
    · exact ih _ _
    · exact (List.prefix_append _ _).trans (ih _ _)

/-- Even arbitrary adaptive code cannot distinguish table changes at
coordinates for which the prior log already fixes an answer. -/
theorem invisible {X : Type} (g : Algo Raw.O X) (h : RawLog) {s t : Tape}
    (eq : ∀ k, h.lookup k = none → s k = t k) :
    Drift.Table.play s g h = Drift.Table.play t g h := by
  induction g generalizing h with
  | done => rfl
  | query k next ih =>
    rw [Drift.Table.play,Drift.Table.play]
    cases old : h.lookup k with
    | some a => exact ih a h eq
    | none =>
      rw [eq k old]
      apply ih
      intro j miss
      apply eq
      rw [Log.lookup_append] at miss
      cases look : h.lookup j with
      | none => rfl
      | some a => rw [look] at miss; contradiction

/-- A family with all counters 0 through n. The lookup uses the full
raw key, so no unrelated length, flag, chaining value or counter changes. -/
def put {n : ℕ} (b : Block) (r : Batch n) (t : Tape) : Tape := fun k =>
  if hit : ∃ i : Fin (n+1), key b i.val = k then r hit.choose else t k

theorem get {n : ℕ} (limit : n < 2^64) (b : Block) (r : Batch n) (t : Tape) :
    stream (put b r t) b n = r := by
  funext j
  unfold stream put
  have hit : ∃ i : Fin (n+1), key b i.val = key b j.val := ⟨j,rfl⟩
  rw [dite_eq_left hit]
  exact congrArg r (Fin.ext ((identity (by omega) (by omega)).mp hit.choose_spec).2)

theorem outside {n : ℕ} (b : Block) (r : Batch n) (t : Tape) (k : Key)
    (miss : ∀ i : Fin (n+1), key b i.val ≠ k) :
    put b r t k = t k := by simp [put,not_exists.mpr miss]

theorem restore {n : ℕ} (limit : n < 2^64) (b : Block) (r : Batch n) (t : Tape) :
    put b (stream t b n) (put b r t) = t := by
  funext k
  by_cases seen : ∃ i : Fin (n+1), key b i.val = k
  · obtain ⟨i,rfl⟩ := seen
    exact congrFun (get limit b (stream t b n) (put b r t)) i
  · rw [outside _ _ _ _ (not_exists.mp seen),outside _ _ _ _ (not_exists.mp seen)]

variable {n : ℕ} {A R : Type} (split : Batch n ≃ A × R) (b : Block)

def inject (a : A) (t : Tape) := put b (split.symm (a,(split (stream t b n)).2)) t

theorem assigned (limit : n < 2^64) (a : A) (t : Tape) :
    split (stream (inject split b a t) b n) = (a,(split (stream t b n)).2) := by
  rw [inject,get limit,Equiv.apply_symm_apply]

def swap (p : A × Tape) : A × Tape :=
  ((split (stream p.2 b n)).1,inject split b p.1 p.2)

theorem involutive (limit : n < 2^64) : Function.Involutive (swap split b) := by
  rintro ⟨a,t⟩
  simp only [swap,assigned split b limit]
  unfold inject
  rw [get limit,Equiv.apply_symm_apply,Prod.mk.eta,Equiv.symm_apply_apply,restore limit]

/-- Sample only the requested ideal answer and use the raw table as
residual entropy. The identity is against arbitrary tests of the full
table, not just a projection onto the challenge. -/
theorem exchange [Fintype A] [Nonempty A] (limit : n < 2^64) (pay : Tape → ℝ) :
    (𝔼 a : A, 𝔼 t : Tape, pay (inject split b a t)) = 𝔼 t : Tape, pay t := by
  let inv := involutive split b limit
  have eq := Fintype.expect_equiv (⟨swap split b,swap split b,inv,inv⟩ : Equiv.Perm (A × Tape))
    (fun p => pay (inject split b p.1 p.2)) (fun p => pay p.2) (fun _ => rfl)
  rw [← Finset.univ_product_univ,Finset.expect_product,Finset.expect_product] at eq
  simpa only [Fintype.expect_const] using eq

end Ironwood.Boundary.Speculation
