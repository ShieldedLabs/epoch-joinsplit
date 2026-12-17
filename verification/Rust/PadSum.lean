import Rust.FinalEquation

/-! A common invariant for all four loops in the translated bridge
evaluation. Each address is an index in the original committed word. -/
noncomputable section
namespace Ironwood.Verifier.Rust.PadSum
open Aeneas Aeneas.Std Result ControlFlow WP
open epoch_joinsplit epoch_joinsplit.field.gf128 composition.bridge
open Ironwood.Commitment.Address Ironwood.Composition
open Native (Represents mac)
set_option maxHeartbeats 950000
set_option maxRecDepth 6400

def address (p : Slot) := flat p.1 p.2

structure Reads (h eq : Slice F128) (e mask : Usize) (v : Word) : Prop where
  atSlot : ∀ (a : Usize) (p : Slot), a.val = address p →
    folded_at h eq e mask a ⦃ x => x = get v p ⦄

theorem reads {h eq : Slice F128} {e mask : Usize} {word coeff : ℕ → F128}
    (hw : MaskRuns.Values h 128 word) (he : MaskRuns.Values eq 8192 coeff)
    (depth : e.val = 13) (width : mask.val = 8191) :
    Reads h eq e mask (fun i j => MaskRuns.pull word coeff (flat i j)) := by
  constructor
  intro a p pos
  have bits : e.val < System.Platform.numBits := by
    rcases System.Platform.numBits_eq with hb | hb <;> omega
  have lt : a.val < 128*2^13 := pos ▸ Privacy.Mask.Weights.inside p.1 p.2
  unfold folded_at
  step as ⟨hi,hhi⟩
  rw [Nat.shiftRight_eq_div_pow,depth] at hhi
  have bound : hi.val < h.val.length := by rw [hw.size,hhi]; omega
  step as ⟨x,hx⟩
  step as ⟨lo,hlo⟩
  have low : lo.val = a.val % 8192 := by
    rw [hlo,UScalar.val_and,width]
    exact Nat.and_two_pow_sub_one_eq_mod _ 13
  have fit : lo.val < eq.val.length := by rw [he.size,low]; omega
  step as ⟨y,hy⟩
  rw [Native.mul_ok,spec_ok,hx,hy,hw.get,he.get,hhi,low,pos]
  rfl

abbrev Body := UnredAcc → Usize → Result (ControlFlow (UnredAcc × Usize) UnredAcc)

theorem sum_loop (body : Body) (terms : List F128) {s : UnredAcc} {z : F128}
    (init : Represents s z)
    (advance : ∀ (acc : UnredAcc) (i : Usize) (x : F128), Represents acc x →
      ∀ hi : i.val < terms.length, body acc i ⦃ r =>
        match r with
        | done _ => False
        | cont (b,j) => j.val = i.val+1 ∧ Represents b (x + terms[i.val]) ⦄)
    (stop : ∀ acc i, i.val = terms.length → body acc i = ok (done acc)) :
    loop (fun (b,j) => body b j) (s,0#usize) ⦃ y => Represents y (z + terms.sum) ⦄ := by
  apply loop.spec_decr_nat (fun p => terms.length - p.2.val)
    (fun p => p.2.val ≤ terms.length ∧ Represents p.1 (z + (terms.take p.2.val).sum))
  · rintro ⟨b,i⟩ ⟨le,inv⟩
    dsimp only at le inv
    by_cases lt : i.val < terms.length
    · apply spec_mono (advance b i _ inv lt)
      rintro (⟨c,j⟩|r) good
      · obtain ⟨inc,next⟩ := good
        simp only
        rw [inc,List.take_succ_eq_append_getElem lt,List.sum_append,List.sum_singleton,← add_assoc]
        exact ⟨⟨by omega,next⟩,by omega⟩
      · contradiction
    · have eq : i.val = terms.length := by omega
      simp [stop b i eq,eq] at inv ⊢
      exact inv
  · simpa using init

end Ironwood.Verifier.Rust.PadSum
