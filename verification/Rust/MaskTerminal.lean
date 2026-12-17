import Rust.MaskDot
import Rust.Equality
import Rust.Crossing

/-! The address split at 13 folds selects a terminal value and its
multilinear weight. The coefficients are exactly those of the bridge. -/
noncomputable section
namespace Ironwood.Verifier.Rust.MaskRuns
open Aeneas Aeneas.Std Result WP
open epoch_joinsplit epoch_joinsplit.outer.layout epoch_joinsplit.field.gf128
open MaskWeights.terminal.closure.Insts
open Ironwood.Inner Ironwood.Boundary.Simulator.Flow Ironwood.Commitment.Address
set_option maxHeartbeats 800000
set_option maxRecDepth 5000

structure Values (s : Slice F128) (n : ℕ) (f : ℕ → GF128) : Prop where
  size : s.val.length = n
  get : ∀ i (hi : i < s.val.length), s.val[i] = f i

variable {h eq : Slice F128} {word coeff : ℕ → GF128}
    (hw : Values h 128 word) (he : Values eq 8192 coeff)

def pull (word coeff : ℕ → GF128) (a : ℕ) := word (a / 8192) * coeff (a % 8192)

include hw he in
private theorem access {e : Usize} (depth : e.val = 13) (a : Usize) (lt : a.val < 2^20) :
    CoreOpsFunctionFnTupleUsizeF128.call (h,e,eq) a ⦃ y => y = pull word coeff a.val ⦄ := by
  have bits : e.val < System.Platform.numBits := by
    rcases System.Platform.numBits_eq with hb | hb <;> omega
  have size : eq.len.val = 8192 := he.size
  unfold CoreOpsFunctionFnTupleUsizeF128.call
  step as ⟨hi,hhi⟩
  rw [Nat.shiftRight_eq_div_pow,depth] at hhi
  have bound : hi.val < h.val.length := by rw [hw.size,hhi]; omega
  step as ⟨x,hx⟩
  step as ⟨mask,hm⟩
  step as ⟨lo,hlo⟩
  have low : lo.val = a.val % 8192 := by
    rw [hlo,UScalar.val_and,hm,size]
    exact Nat.and_two_pow_sub_one_eq_mod _ 13
  have fit : lo.val < eq.val.length := by rw [he.size,low]; omega
  step as ⟨y,hy⟩
  rw [Native.mul_ok,spec_ok,hx,hy,hw.get,he.get,hhi,low]
  rfl

private theorem terminalSize {s : MaskSchedule} (p : Prepared s) :
    s.terminal_len ⦃ n => n.val = 128 ⦄ := by
  unfold MaskSchedule.terminal_len MaskSchedule.word_len
  apply spec_bind (Native.powerOfTwo _ (by rw [p.width]; decide))
  intro n len
  have bits : s.total_folds.val < System.Platform.numBits := by
    rw [p.folds]
    rcases System.Platform.numBits_eq with hb | hb <;> omega
  step as ⟨y,hy⟩
  rw [hy,len,p.width,p.folds,Nat.shiftRight_eq_div_pow]
  decide

include hw he in
theorem terminal {m : MaskWeights} (p : Prepared m.schedule) {w : Fin 2248 → GF128}
    (weights : m.weights.val = List.ofFn w) :
    m.terminal h eq ⦃ y =>
      y = Outer.Equation.dot (Weights.place w) (fun i j => pull word coeff (flat i j)) ⦄ := by
  unfold MaskWeights.terminal MaskSchedule.block_size
  apply spec_bind (Native.powerOfTwo _ (by rw [p.folds]; decide))
  intro n len
  rw [p.folds] at len
  have block : eq.len = n := UScalar.eq_of_val_eq (he.size.trans len.symm)
  simp only [massert,ite_eq_left block,bind_ok]
  apply spec_bind (terminalSize p)
  intro k width
  have slots : h.len = k := UScalar.eq_of_val_eq (hw.size.trans width.symm)
  rw [ite_eq_left slots,bind_ok]
  exact evaluate _ _ _ _ (access hw he p.folds) p weights

include hw he in
theorem bridge {port t schedule vc b alpha}
    (prepared : Prepared schedule)
    (crossing : BridgeProof.Represents port t schedule vc b alpha) :
    vc.mask_weights.terminal h eq ⦃ y =>
      y = Outer.Equation.dot b.weights (fun i j => pull word coeff (flat i j)) ⦄ := by
  obtain ⟨w,data,place⟩ := crossing.weights
  rw [place]
  exact terminal hw he (crossing.masks.symm ▸ prepared) data

/- The actual 13 folds supply all 8192 coefficients, least significant
coordinate first. Equality.basis_eq identifies these with the binary basis. -/
include hw in
theorem fromFolds {port t schedule vc b alpha}
    (prepared : Prepared schedule)
    (crossing : BridgeProof.Represents port t schedule vc b alpha)
    {point} {r : ℕ → GF128} (folds : Values point 13 r) :
    epoch_joinsplit.eq.eq_table_boolean point ⦃ tbl =>
      vc.mask_weights.terminal h tbl.deref ⦃ y =>
        y = Outer.Equation.dot b.weights
          (fun i j => pull word (Native.Equality.weight r 13) (flat i j)) ⦄ ⦄ := by
  apply spec_mono (Native.Equality.table point r (by rw [folds.size]; decide) folds.get)
  intro tbl values
  rw [folds.size] at values
  apply bridge hw _ prepared crossing
  have data : tbl.deref.val = tbl.val := by simp [alloc.vec.Vec.deref]
  constructor
  · rw [data]; exact values.1
  · rw [data]; exact values.2

end Ironwood.Verifier.Rust.MaskRuns
