import Rust.SwitchTable
import Rust.Precomp

/-! The direct and repeated cases share one lane traversal. Each skips
zero lanes and accumulates all remaining products before one reduction. -/
noncomputable section
namespace Ironwood.Verifier.Rust.Native.SwitchBasis
open Aeneas Aeneas.Std Result WP Finset
open epoch_joinsplit.field.gf128 epoch_joinsplit.field.linear epoch_joinsplit.frobenius.evaluate
open Ironwood.Inner DriftLab
open scoped Classical
set_option maxHeartbeats 1050000
set_option maxRecDepth 5600

theorem nonzero (a : F128) :
    core.cmp.PartialEq.ne.trait_default F128.Insts.CoreCmpPartialEqF128 a 0 =
      ok (decide (a ≠ 0)) := by
  simp [core.cmp.PartialEq.ne.trait_default,core.cmp.PartialEq.ne.default,compare_eq]

def laneSum (start : ℕ) (lanes : List F128) (g : F128 → F128) (n : ℕ) :=
  ∑ j ∈ range n, traceWeight start j * g (lookup lanes j)

variable {s : Switch} {L : F128 →+ F128}

theorem coefficient (valid : Valid s L) (start : Usize) (d : Slice F128)
    (fit : start.val + d.val.length ≤ 128) {T : Type}
    (f : core.ops.function.Fn T F128 F128) (image : T) (g : F128 → F128)
    (zero : g 0 = 0) (eval : ∀ x, f.call image x ⦃ t => t = g x ⦄) :
    Switch.coefficient f s start d image
      ⦃ t => t = laneSum start.val d.val g d.val.length ⦄ := by
  unfold Switch.coefficient
  apply spec_bind empty
  intro init hinit
  refine spec_bind (Pₘ := fun t =>
    Represents t (laneSum start.val d.val g d.val.length)) ?_ (fun _ h => finish h)
  unfold Switch.coefficient_loop
  apply loop.spec_decr_nat (fun r => d.val.length - r.2.2.val)
    (fun r => r.1 = s ∧ r.2.2.val ≤ d.val.length ∧
      Represents r.2.1 (laneSum start.val d.val g r.2.2.val))
  · rintro ⟨s',a,j⟩ ⟨hs,le,inv⟩
    dsimp only at hs le inv
    subst s'
    simp only [Switch.coefficient_loop.body]
    split
    · step as ⟨x,hx⟩
      rw [← Convolution.get] at hx
      simp only [F128.ZERO,bind_ok,nonzero,decide_eq_true_eq]
      split
      · simp only [Aeneas.Std.bind_assoc]
        step as ⟨k,hk⟩
        step as ⟨u,hu⟩
        apply spec_bind (eval x)
        rintro _ rfl
        apply spec_bind (mac inv u (g x))
        intro b hb
        step as ⟨next,hn⟩
        refine ⟨by scalar_tac,?_,by scalar_tac⟩
        rw [hn,laneSum,sum_range_succ,traceWeight,← valid.trace,← hk,Convolution.get (by scalar_tac),← hu,← hx]
        exact hb
      · rename_i skip
        simp only [bind_ok]
        step as ⟨next,hn⟩
        refine ⟨by scalar_tac,?_,by scalar_tac⟩
        rw [hn,laneSum,sum_range_succ,← hx,not_not.mp skip,zero,mul_zero,add_zero]
        exact inv
    · rw [spec_ok]
      rwa [show j.val = d.val.length by scalar_tac] at inv
  · exact ⟨rfl,by scalar_tac,by simpa [laneSum] using hinit⟩

end Ironwood.Verifier.Rust.Native.SwitchBasis
