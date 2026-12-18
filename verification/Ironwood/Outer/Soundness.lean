module
public import Ironwood.Outer.Fold
public import Ironwood.Outer.Adaptive
public import Drift.Oracle.Proofs.Allowance

/-! The probe pays for the whole family of attempts. The endpoint reply
and the nonce each select one of the continuations already covered.
See `step_sound` for the composition in protocol order. -/
@[expose] public section
noncomputable section
namespace Ironwood.Outer
open Drift Binary Folding Finset
open scoped Classical

variable {F I D : Type} [Field F] {s : Shape} (O : D → Type)
  [Fintype I] [Fintype F] (v : View F I s.m s.depth) (bad : Pins F s → Prop)
  [∀ d, Fintype (O d)] [∀ d, Nonempty (O d)]

namespace Fold

theorem announce_sound (n : ℕ) : Accounted (announce O v bad n) (fun _ => 0) := by
  apply Accounted.ofNonincrease
  intro l x h a run w
  change some (Announced.mk x h) = some a at run
  cases run
  cases w <;> exact sub_nonpos.mpr le_rfl

theorem reply_sound (n : ℕ) : Accounted (reply O v bad n) (fun _ => 0) := by
  apply Accounted.ofNonincrease
  intro l z e y run w
  change some (Answered.mk z e) = some y at run
  cases run
  have back : w.bind ((reply O v bad n).extract l z e) = w := by cases w <;> rfl
  rw [back]
  apply sub_nonpos.mpr
  exact le_sup' (f := fun u => (answered O v bad n).potential l (Answered.mk z u) w)
    (mem_univ e)

theorem close_sound (n : ℕ) : Accounted (close O v bad n) (fun _ => 0) := by
  apply Accounted.ofNonincrease
  intro l y i z run w
  change Answered F s n at y
  simp only [close,Algo.replay_bind,Algo.replay] at run
  obtain ⟨c,hc,eq⟩ := Option.bind_eq_some_iff.mp run
  cases eq
  simp [trial,Algo.replay,Option.bind_eq_some_iff] at hc
  obtain ⟨_,hit,eq⟩ := hc
  cases eq
  have back : w.bind ((close O v bad n).extract l y i) = w := by cases w <;> rfl
  rw [back]
  apply sub_nonpos.mpr
  have le := le_sup' (f := outcome O v bad l y w) (mem_univ i)
  apply le_trans _ le
  unfold outcome
  rw [hit]

variable (b : Budget s v)

/-- Bound the maximum over endpoint vectors and nonces on the final log.
The maximum is only used in the proof. The verifier makes a single probe. -/
theorem probe_sound (n : ℕ) :
    Accounted (probe O v b.bad n) (Log.weightedCount (fee n)) := by
  refine ⟨⟨Adaptive.total root (ledger O v b n), by simp [Adaptive.total,Adaptive.active],
    allowance_nonneg O v b n, drift O v b n⟩,?_⟩
  intro l a u z run w
  change Announced F s n at a
  simp [probe,Algo.replay,Option.bind_eq_some_iff] at run
  obtain ⟨p,hp,eq⟩ := run
  cases eq
  have back : w.bind ((probe O v b.bad n).extract l a u) = w := by cases w <;> rfl
  rw [back]
  apply sub_le_iff_le_add.mpr
  simp only [probed,answered]
  apply sup'_le
  intro e _
  apply sup'_le
  intro i _
  let y := Answered.mk (Probed.mk a p u) e
  change outcome O v b.bad l y w i ≤ _
  unfold outcome
  cases hc : l.lookup (y.key i) with
  | none => exact le_add_of_nonneg_left (allowance_nonneg O v b n l)
  | some c =>
    exact sub_le_iff_le_add.mp (covers O v b l a.state a.header.packet u p e i c hp hc w)

end Fold

open Fold

theorem step_sound (b : Budget s v) (n : ℕ) :
    Accounted (step O v b.bad n) (Log.weightedCount (fee n)) := by
  have moves := (announce_sound O v b.bad n).compose (
    (probe_sound O v b n).compose (
      (reply_sound O v b.bad n).compose (close_sound O v b.bad n)))
  simp only [zero_add,add_zero] at moves
  exact moves.repack (fun _ _ _ => le_rfl)

end Ironwood.Outer
