import Ironwood.Composition.Budget
import Boundary.Compression.EntryBytes
import Boundary.Compression.Recovery

/-! A raw compression key can pay for its own residual bits and one
structured query. The second entry does not incur another compression
collision charge, nor is the residual answer a second structured trial. -/
noncomputable section
namespace Ironwood.Boundary
open DriftLab Outer.Family Online
open scoped Classical

/-- Count all ideal entries, including those used for simulator entropy.
At a raw call only roots exposed by earlier structured calls are at risk. -/
structure Tally (h : Online.Log) (r s : ℕ) : Prop where
  raw_count : (raw h).length = r
  total : h.length = r + s
  roots : (exposed h).card ≤ 3*s
  guesses : exposure h ≤ 2*(r : ℝ)*(r+1)/2^256

namespace Tally
variable {h : Online.Log} {r s : ℕ}

theorem empty : Tally [] 0 0 := by
  constructor <;> simp [raw,slice,exposed,exposure,DriftLab.Log.sumFresh]

private theorem fee (h : Online.Log) (e : DriftLab.Entry Online.Oracle) :
    exposure (h ++ [e]) = exposure h + Online.fee h e := by
  simp [exposure,DriftLab.Log.sumFresh]

theorem compression (paid : Tally h r s) (order : s ≤ r+1)
    (k : Security.Key) (a : Security.Answer) :
    Tally (h ++ [⟨⟨.raw,k⟩,a⟩]) (r+1) s := by
  constructor
  · unfold raw
    rw [same,List.length_append,List.length_singleton,paid.raw_count]
  · rw [List.length_append,List.length_singleton,paid.total]; omega
  · rw [exposed_append]
    simpa [Context.roots] using paid.roots
  · have cap : ((guessesAt h).card : ℝ) ≤ 3*((r:ℝ)+1) := by
      exact_mod_cast (Finset.card_filter_le _ _).trans
        (paid.roots.trans (Nat.mul_le_mul_left 3 order))
    rw [fee]
    apply le_trans (add_le_add paid.guesses (div_le_div_of_nonneg_right cap (by positivity)))
    push_cast
    rw [← add_div]
    apply div_le_div_of_nonneg_right _ (by positivity)
    linarith [Nat.cast_nonneg (α := ℝ) r]

theorem draw (paid : Tally h r s) {b : Context} (ne : b ≠ .raw)
    (k : Input b) (a : Reply b k) :
    Tally (h ++ [⟨⟨b,k⟩,a⟩]) r (s+1) := by
  constructor
  · unfold raw
    rw [other h a ne]
    exact paid.raw_count
  · rw [List.length_append,List.length_singleton,paid.total,Nat.add_assoc]
  · have cap : b.roots.card ≤ 3 := by
      have two (x y : Security.Digest) : ({x,y} : Finset Security.Digest).card ≤ 2 :=
        (Finset.card_insert_le _ _).trans (by simp)
      have three (x y z : Security.Digest) : ({x,y,z} : Finset Security.Digest).card ≤ 3 :=
        (Finset.card_insert_le _ _).trans (Nat.add_le_add_right (two y z) 1)
      cases b with
      | second a b => exact (two _ _).trans (by decide)
      | third a b c | terminal a b c => exact three _ _ _
      | _ => simp [Context.roots]
    rw [exposed_append]
    apply (Finset.card_union_le _ _).trans
    have := paid.roots
    omega
  · rw [fee]
    have zero : Online.fee h ⟨⟨b,k⟩,a⟩ = 0 := by cases b <;> simp_all [Online.fee]
    rw [zero,add_zero]
    exact paid.guesses

theorem cost (paid : Tally h r s) {n : ℕ} (hr : r ≤ n) (hs : s ≤ n) :
    Composition.bound h ≤ Composition.ceiling n := by
  have st := Composition.structured_only h
  rw [paid.raw_count,paid.total,Nat.cast_add,add_div] at st
  have m : Commitment.cost (raw h) ≤ 2*(n : ℝ)*(n+1)/2^256 := by
    dsimp only [Commitment.cost]
    rw [paid.raw_count,← mul_assoc]
    gcongr
  have g : exposure h ≤ 2*(n : ℝ)*(n+1)/2^256 := by
    apply paid.guesses.trans
    gcongr
  have le : (s:ℝ)/2^128 ≤ (n:ℝ)/2^128 := by gcongr
  unfold Composition.bound Online.bound Composition.ceiling
  linarith only [m,g,st,le]

end Tally
end Ironwood.Boundary
