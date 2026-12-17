import Rust.Encode64

/-! Transpose the verified product by evaluating its output against
every shift of the top-coefficient functional. -/
noncomputable section
namespace Ironwood.Verifier.Rust.Native.Convolution
open Aeneas Aeneas.Std Result WP Finset
open epoch_joinsplit.field.gf128 epoch_joinsplit.frobenius.algebra
set_option maxHeartbeats 800000

def response (p w : Coeff) (i : ℕ) := ∑ j ∈ range 64, p j * w (i+j)

theorem responds (p : Coeff) {w : Coeff} (hw : Recurs w) : Recurs (response p w) := by
  intro i
  simp only [response,← sum_add_distrib,← mul_add]
  refine sum_congr rfl fun j _ => ?_
  rw [show i+64+j = i+j+64 by omega,hw]
  simp only [show ∀ k, i+k+j = i+j+k by intro k; omega]

theorem transposed {a b : Poly} {p w : Coeff} (data : Reads a.val 64 p)
    (input : Encodes b w) :
    poly64_mul a b ⦃ c => Encodes c (response p w) ⦄ := by
  have each (i : ℕ) :
      poly64_mul a b ⦃ c => dualAt (lookup c.val) i = response p w i ⦄ := by
    have shifted : Recurs (fun j => moment (i+j)) := by
      intro j
      simp only [← Nat.add_assoc]
      exact sequence (i+j)
    apply spec_mono (multiply data (q := lookup b.val) (by
      exact ⟨by simp,fun _ h => (get h).symm⟩) shifted)
    intro c h
    unfold Encodes at input
    rw [dualAt,h,← input]
    simp only [response,pairSum,dualAt,dot,mul_sum,mul_assoc,Nat.add_assoc]
  cases eq : poly64_mul a b <;> simp only [eq,spec_ok,spec_vis,spec_div] at each ⊢
  · exact funext each
  · exact each 0
  · exact each 0

theorem sum_encoded {a b c : Poly} {p q : Coeff} (x : Encodes a p) (y : Encodes b q)
    (data : Reads c.val 64 (lookup a.val + lookup b.val)) : Encodes c (p+q) := by
  unfold Encodes at *
  funext i
  rw [← x,← y,dualAt,dot_reads data _ _ le_rfl]
  simp only [dualAt,dot,Pi.add_apply,add_mul,sum_add_distrib]

end Ironwood.Verifier.Rust.Native.Convolution
