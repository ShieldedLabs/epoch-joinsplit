module
public import Ironwood.Online.Log
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Tactic.Linarith

/-! The raw guard already protects all references in compression inputs.
An ideal challenge can also expose a digest before its first raw use.
Charge a later raw answer that hits any such public root. -/
@[expose] public section
noncomputable section
namespace Ironwood.Online
open DriftLab Outer Outer.Family Commitment
open FiatShamir.Blake3 (Digest)
open scoped Classical BigOperators

/-- Existing producers are already protected by the ordinary collision
    guard. Only a root named before its producer needs the extra charge. -/
def guessesAt (l : Log) := (exposed l).filter fun d => ¬ ∃ e ∈ raw l, d = e.output.1

def hit (h : Log) : Entry Oracle → ℝ
  | ⟨⟨.raw,_⟩,a⟩ => if a.1 ∈ guessesAt h then 1 else 0
  | _ => 0

def fee (h : Log) : Entry Oracle → ℝ
  | ⟨⟨.raw,_⟩,_⟩ => ((guessesAt h).card : ℝ) / 2^256
  | _ => 0

def hits := DriftLab.Log.sumFresh hit
def exposure := DriftLab.Log.sumFresh fee

theorem hits_append (l : Log) (e : Entry Oracle) :
    hits (l ++ [e]) = hits l + hit l e := by simp [hits,DriftLab.Log.sumFresh]

theorem hits_nonneg (l : Log) : 0 ≤ hits l := by
  induction l using List.reverseRecOn with
  | nil => simp [hits,DriftLab.Log.sumFresh]
  | append_singleton l e ih =>
    rw [hits_append]
    refine add_nonneg ih ?_
    obtain ⟨⟨i,j⟩,a⟩ := e
    cases i <;> simp [hit]
    split <;> simp

def guesses : Allowance exposure where
  value := hits
  empty := by simp [hits,DriftLab.Log.sumFresh]
  nonneg := hits_nonneg
  drift := by
    rintro l _ ⟨b,i⟩ _
    have step (e : Entry Oracle) : exposure (l ++ [e]) = exposure l + fee l e := by
      simp [exposure,DriftLab.Log.sumFresh]
    simp only [hits_append,step,Finset.expect_sub_distrib,Finset.expect_add_distrib,
      Fintype.expect_const]
    cases b <;> simp only [hit,fee,Fintype.expect_const,add_zero,le_refl]
    have avg : (𝔼 a : Digest × Digest, if a.1 ∈ guessesAt l then (1 : ℝ) else 0) =
        ((guessesAt l).card : ℝ) / 2^256 := by
      rw [Chain.firstHalf,FiatShamir.Blake3.stateSize,Nat.cast_pow,Nat.cast_ofNat]
    rw [avg]
    linarith

/-- On a clean run every later explanation of a root is available at
    its first ideal use, even if no raw query had mentioned it yet. -/
theorem fixed (l : Log) (ok : Safe LaneCodec.iv (raw l)) (small : hits l < 1) (d : Digest) :
    before l d <+: raw l ∧ Fixed (before l d) (raw l) d := by
  induction l using List.reverseRecOn with
  | nil =>
    rw [unseen _ (by simp [exposed])]
    exact ⟨List.prefix_refl _,fun e h eq => eq ▸ ok.here e h⟩
  | append_singleton l e ih =>
    obtain ⟨⟨b,k⟩,a⟩ := e
    rw [before_append]
    rw [hits_append] at small
    split
    · rename_i seen
      by_cases eq : b = .raw
      · subst b
        unfold raw at ok ⊢
        rw [same] at ok ⊢
        simp only [hit] at small
        have ne : a.1 ≠ d := by
          intro eq
          have absent : ¬ ∃ e ∈ raw l, d = e.output.1 := by
            rintro ⟨e,old,out⟩
            apply ok.split.2.1
            simp [Chain.avoid,eq,out]
            grind
          have guessed : d ∈ guessesAt l := Finset.mem_filter.mpr ⟨seen,absent⟩
          rw [eq,ite_eq_left guessed] at small
          linarith [hits_nonneg l]
        obtain ⟨cut,keep⟩ := ih ok.split.1 (by split at small <;> linarith)
        refine ⟨cut.trans (List.prefix_append ..),?_⟩
        intro e mem equal
        rcases List.mem_append.mp mem with prior | now
        · exact keep e prior equal
        · obtain rfl := List.mem_singleton.mp now
          exact (ne equal).elim
      · unfold raw at ok ⊢
        rw [other l a eq] at ok ⊢
        exact ih ok (by cases b <;> simp_all only [hit,add_zero,not_true_eq_false])
    · exact ⟨List.prefix_refl _,fun e h eq => eq ▸ ok.here e h⟩

end Ironwood.Online
