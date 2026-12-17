import Rust.Profile

/-! The flat traversal covers both a single public unit contribution
and a sequence of equally spaced frame invocations. -/
noncomputable section
namespace Ironwood.Verifier.Rust.Native.SwitchBasis
open Aeneas Aeneas.Std Result WP Finset
open epoch_joinsplit.field.gf128 epoch_joinsplit.frobenius.evaluate
open Indexed.Insts
open Convolution (Coeff)
set_option maxHeartbeats 800000
set_option maxRecDepth 5000

def total (n : ℕ) (a w : Coeff) (g : F128 → F128) :=
  ∑ i ∈ range n, w i * g (a i)

variable {T : Type} (f : core.ops.function.Fn T Usize (F128 × F128))
    {n : Usize} {pair : T} {a w : Coeff}

theorem flat (pairs : Columns.Pairs f n pair a w) :
    Traversal (Epoch_joinsplitFrobeniusEvaluatePairs f) (n,pair) (total n.val a w) := by
  intro S step state g add init zero
  change Epoch_joinsplitFrobeniusEvaluatePairs.fold f step (n,pair) init state
    ⦃ t => Represents t (total n.val a w g) ⦄
  unfold Epoch_joinsplitFrobeniusEvaluatePairs.fold Epoch_joinsplitFrobeniusEvaluatePairs.fold_loop
  apply loop.spec_decr_nat (fun s => n.val - s.2.val)
    (fun s => s.2.val ≤ n.val ∧ Represents s.1 (total s.2.val a w g))
  · rintro ⟨u,i⟩ ⟨le,inv⟩
    dsimp only at le inv
    simp [Epoch_joinsplitFrobeniusEvaluatePairs.fold_loop.body]
    split
    · apply spec_bind (pairs i (by scalar_tac))
      rintro _ rfl
      apply spec_bind (add _ _ _ _ inv)
      intro v hv
      step as ⟨j,hj⟩
      refine ⟨by scalar_tac,?_,by scalar_tac⟩
      rw [hj,total,sum_range_succ]
      exact hv
    · rw [spec_ok]
      rwa [show i.val = n.val by scalar_tac] at inv
  · exact ⟨by scalar_tac,by simpa [total] using zero⟩

theorem indexed {s : Switch} {L : F128 →+ F128} (valid : Valid s L)
    (start : Usize) (d : Slice F128) (fit : start.val + d.val.length ≤ 128)
    (room : n.val * d.val.length ≤ Usize.max) (pairs : Columns.Pairs f n pair a w) :
    Switch.indexed f s start d n pair
      ⦃ r => r = total n.val a w (packed L start.val d.val) ⦄ :=
  contract _ valid start d fit n room (flat f pairs)

end Ironwood.Verifier.Rust.Native.SwitchBasis
