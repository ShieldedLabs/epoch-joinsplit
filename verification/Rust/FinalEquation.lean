import Rust.HistoryDot

/-! The last ordinary test in the streaming game is precisely the Rust
comparison when the application linear functional has been evaluated.
This includes the public correction even if a challenge is zero. -/
noncomputable section
namespace Ironwood.Verifier.Rust.Fold
open Aeneas Aeneas.Std Result
open epoch_joinsplit epoch_joinsplit.field.gf128 outer.claim
open Ironwood.Boundary Simulator.Flow Ironwood.Composition
open Drift Binary
set_option maxHeartbeats 1300000
set_option maxRecDepth 7800
set_option synthInstance.maxSize 7000

def linearValue (L : Layout) (I : Circuit) (b : Batch) (v rs : List F128) :=
  Outer.Equation.dot (L.mixed I b.response b.a b.d).coeff (pulledTable v rs) +
    publicTerm L I b * rs.prod

private theorem add_mask (w mask t : Word) (alpha : F128) :
    Outer.Equation.dot (w + fun i j => alpha * (mask i j + 0)) t =
      Outer.Equation.dot w t + alpha * Outer.Equation.dot mask t := by
  change (∑ i, ∑ j, (w i j + alpha * (mask i j + 0)) * t i j) =
    (∑ i, ∑ j, w i j * t i j) + alpha * ∑ i, ∑ j, mask i j * t i j
  simp only [add_zero,add_mul,mul_assoc,Finset.sum_add_distrib,Finset.mul_sum]

private theorem finish_eq (x m e off y : F128) :
    x + m + e = y ↔ x + off + (m + e) = y + off := by
  rw [show x + off + (m + e) = x + m + e + off by abel,add_left_inj]

theorem terminal_iff {scalar : F128} {circ : Security.Public → Circuit} {layout : Security.Public → Layout}
    {q pin b alpha d z} (hist : History (Review.Protocol.setup scalar) (publicTerm (layout q) (circ q) b)
      (Pipe.initial circ layout q pin b alpha) d z)
    (target : d.target = z.ordinary.target + correction (publicTerm (layout q) (circ q) b) d)
    {key : outer.Key} (config : Stage.Configured key) (prepared : MaskRuns.Prepared key.masks)
    {port t vc} (cross : BridgeProof.Represents port t key.masks vc b alpha)
    {v : Slice F128} {h : Outer.Terminal.Column F128}
    (word : v.val = List.ofFn (h Fin.elim0 ∘ (Drift.Coding.index 7).symm))
    {tbl y} (weights : epoch_joinsplit.eq.eq_table_boolean d.folds.deref = ok tbl)
    (run : d.terminal key.encoders scalar vc.mask_weights vc.alpha v tbl.deref = ok y) :
    z.ordinary.holds h ↔ linearValue (layout q) (circ q) b v.val d.folds.val + y = d.target := by
  obtain ⟨l,r,links,outerEq⟩ := terminal hist config prepared cross word weights run
  have dot := hist.dot links word
  erw [Pipe.initial,current_start (s := Outer.First.shape)] at dot
  have mask := add_mask ((layout q).mixed (circ q) b.response b.a b.d).coeff b.weights
    (pulledTable v.val d.folds.val) alpha
  change Outer.Equation.dot ((layout q).claim (circ q) b alpha).linear _ = _ at mask
  erw [hist.holds_iff,dot,mask,outerEq,target]
  exact finish_eq _ _ _ _ _

end Ironwood.Verifier.Rust.Fold
