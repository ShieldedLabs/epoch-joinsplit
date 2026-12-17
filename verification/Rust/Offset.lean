import Rust.Crossing
import Rust.Equality
import Rust.FoldStage
import Boundary.Compression.OuterPipe

/-! Public slots are absent from the committed private word. The prover
moves their contribution into the initial target. The Rust verifier
accounts for the same quantity at the terminal point. -/
noncomputable section
namespace Ironwood.Verifier.Rust.Fold
open Aeneas Aeneas.Std Result WP
open epoch_joinsplit epoch_joinsplit.field.gf128 outer.claim
open Ironwood.Composition Ironwood.Inner
open DriftLab
set_option maxHeartbeats 850000
set_option maxRecDepth 6100

private theorem pairs_zero (n : ℕ) (w : SC.Coins GF128 n) (p : Messages (Slot × Slot) n) :
    (Layout.pairs n w p).offset = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    obtain ⟨⟨a,b⟩,ws⟩ := w
    obtain ⟨⟨i,j⟩,ps⟩ := p
    change a*0 + b*0 + (Layout.pairs n ws ps).offset = 0
    rw [ih,mul_zero,mul_zero,add_zero,add_zero]

private theorem switches_zero (n : ℕ) (w : Messages GF128 n) (p : Messages Slot n) :
    (Layout.switches n w p).offset = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    obtain ⟨a,ws⟩ := w
    obtain ⟨i,ps⟩ := p
    change a * 0 + (Layout.switches n ws ps).offset = 0
    rw [ih,mul_zero,add_zero]

private theorem roots_zero (n : ℕ) (w : Messages GF128 n) (p : Messages Slot n) :
    (Layout.roots n w p).offset = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    obtain ⟨a,ws⟩ := w
    obtain ⟨i,ps⟩ := p
    change (Frobenius.phi 1).symm a * 0 + (Layout.roots n ws ps).offset = 0
    rw [ih,mul_zero,add_zero]

def publicTerm (L : Layout) (I : Circuit) (b : Batch) :=
  pairing b.response.plan.coeff (L.words I 0)

attribute [local irreducible] Layout.pairs Layout.switches Layout.roots Layout.packed

private theorem packed_offset (L : Layout) (I : Circuit) (i : Fin N) :
    (L.packed I i).offset = L.words I 0 i := by
  have h := (L.packed I i).correct 0
  simp only [Pi.zero_apply,mul_zero,Finset.sum_const_zero,add_zero] at h
  exact h.symm

private theorem linear_offset (L : Layout) (I : Circuit) (z : Plan) :
    (L.linear I z).offset = pairing z.coeff (L.words I 0) := by
  simp only [Layout.linear, Layout.padTerms, Form.add, Form.dot, Form.sum, Form.scale,
    Form.atSlot, packed_offset, pairs_zero, switches_zero, mul_zero, Finset.sum_const_zero, add_zero, pairing]

attribute [local irreducible] Layout.linear pairing

theorem offset (L : Layout) (I : Circuit) (b : Batch) (alpha : F128) :
    (L.claim I b alpha).target = BridgeProof.rhs b alpha + publicTerm L I b := by
  let z := b.response.plan
  let x := b.response.x
  let y := b.response.y
  let u := b.response.u
  change (L.linear I z).offset + y * 0 + u^2 * 0 +
      b.a * ((L.root I z).offset + u * 0) +
      b.d * (lambda z.coins * 0 + u^2 * 0) +
      Opening.target z + x^2 + b.a * x + b.d * y + alpha * (0 + b.mu) =
    Opening.target z + x^2 + b.a * x + b.d * y + b.mu * alpha +
      pairing z.coeff (L.words I 0)
  rw [linear_offset, Layout.root, roots_zero]
  ring

theorem init (t : F128) :
    Deferred.new t ⦃ d => d.target = t ∧ d.folds.val = [] ∧
      d.probes.val = [] ∧ d.links.val = [] ⦄ := by
  unfold Deferred.new outer.WORD_LOG
  apply spec_bind (First.floor_log (v := outer.TERMINAL) (n := 7) (by unfold outer.TERMINAL; rfl))
  intro m log
  step
  simp only [lift,bind_ok]
  have len : outer.STAGES.to_slice.val.length = 3 := by simp [Array.property]
  step
  simp [alloc.vec.Vec.with_capacity,alloc.vec.Vec.new]

private theorem high (r : ℕ → GF128) (n : ℕ) :
    Native.Equality.weight r n (2^n-1) = (List.ofFn fun i : Fin n => r i.val).prod := by
  induction n with
  | zero => simp [Native.Equality.weight]
  | succ n ih =>
    have pos : 0 < 2^n := by positivity
    rw [Native.Equality.weight,pow_succ,ite_eq_right (by omega),
      show 2^n*2-1-2^n = 2^n-1 by omega,ih,List.ofFn_succ',List.concat_eq_append,List.prod_append,
      List.prod_singleton,mul_comm]
    rfl

/-- The public branch in the contraction uses the final equality
coefficient. It is exactly the multiplier in the target correction. -/
theorem factor (d : Deferred) (small : d.folds.val.length < 32) :
    epoch_joinsplit.eq.eq_table_boolean d.folds.deref ⦃ tbl =>
      tbl.val[tbl.val.length-1]? = some d.folds.val.prod ⦄ := by
  let r (i : ℕ) := d.folds.val[i]?.getD 0
  have data : d.folds.deref.val = d.folds.val := by simp [alloc.vec.Vec.deref]
  have get (i) (hi : i < d.folds.deref.val.length) : d.folds.deref.val[i] = r i := by
    simp [data,r,List.getElem?_eq_getElem (by simpa [data] using hi : i < d.folds.val.length)]
  apply spec_mono (Native.Equality.table _ r (by rw [data]; exact small) get)
  intro tbl h
  rw [data] at h
  have pos : 0 < tbl.val.length := by rw [h.1]; positivity
  have eq : (List.ofFn fun i : Fin d.folds.val.length => r i.val) = d.folds.val := by
    apply List.ext_getElem (by simp)
    intro i hi hj
    simp [r]
  rw [List.getElem?_eq_getElem (by omega),h.2,h.1,high,eq]

end Ironwood.Verifier.Rust.Fold
