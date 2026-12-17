import Rust.Columns

/-! The same adjoint table evaluates a weighted sum of switched products
whether the indexed pairs come from lanes or from frame invocations. -/
noncomputable section
namespace Ironwood.Verifier.Rust.Native.SwitchBasis
open Aeneas Aeneas.Std Result WP Finset
open epoch_joinsplit.field.gf128 epoch_joinsplit.field.linear epoch_joinsplit.frobenius.evaluate
open Ironwood.Inner DriftLab Frobenius
open Convolution (Coeff)
set_option maxHeartbeats 950000
set_option maxRecDepth 5300

structure Valid (s : epoch_joinsplit.frobenius.evaluate.Switch) (L : F128 →+ F128) : Prop where
  trace : s.tau.val = List.ofFn gf128TraceBasis.dual
  common : Map s.common L
  encoded : Convolution.Prepared s.encoded (Convolution.images L 1) (Convolution.images L Dual.y)

theorem prepare {ft : GaloisTables} (valid : Tables ft) (rho : Challenges) (rs : Messages F128 7)
    (coins : rho.val = Driver.flatten 7 rs) :
    Switch.prepare ft rho ⦃ s => Valid s (Profiles.switch 7 rs) ⦄ := by
  unfold Switch.prepare
  apply spec_bind (switched ft rho rs valid.powers.1 valid.powers.2 coins)
  intro a ha
  apply spec_bind (ByteTable.linear _ ha)
  intro tab ht
  apply spec_bind (Convolution.prepare_map _ ha)
  intro enc he
  exact (spec_ok _).mpr ⟨valid.trace,ht,he⟩

def weighted (L : F128 →+ F128) (n : ℕ) (a w : Coeff) (x : F128) :=
  ∑ j ∈ range n, w j * L (x * a j)

private theorem image (L : F128 →+ F128) (n : ℕ) (a w : Coeff) (x : F128) :
    Profiles.lookup gf128TraceBasis (Profiles.adjoint gf128TraceBasis L
      (Profiles.subsetSums gf128TraceBasis (fun i : Fin n => a i.val) (fun i => w i.val))) x =
      weighted L n a w x := by
  rw [Profiles.lookup_adjoint]
  simp only [Profiles.subsetSums,sum_mul,mul_assoc]
  rw [sum_comm,weighted,← Fin.sum_univ_eq_sum_range]
  let f := L.comp (AddMonoidHom.mulLeft x)
  refine sum_congr rfl fun i _ => ?_
  rw [← mul_sum]
  exact congrArg (w i.val * ·) (Profiles.eval_basis gf128TraceBasis f (a i.val))

variable {s : epoch_joinsplit.frobenius.evaluate.Switch} {L : F128 →+ F128}

def Evaluates (tab : LookupTable) (g : F128 → F128) :=
  ∀ x, apply_byte_table tab x ⦃ y => y = g x ⦄

theorem table (valid : Valid s L) {T : Type}
    (f : core.ops.function.Fn T Usize (F128 × F128)) (n : Usize) (pair : T)
    (a w : Coeff) (input : Columns.Pairs f n pair a w) :
    Switch.table f s n pair ⦃ t => Evaluates t (weighted L n.val a w) ⦄ := by
  unfold Switch.table
  apply spec_bind (Columns.subset f n pair a w input)
  intro h hh
  apply spec_bind (Convolution.adjoint L hh valid.encoded)
  intro v hv
  apply spec_mono (ByteTable.build hv)
  intro tab ok x
  rw [← image]
  exact ok x

def traceWeight (start : ℕ) (i : ℕ) := lookup (List.ofFn gf128TraceBasis.dual) (start+i)

open Switch.lane_table.closure.Insts in
theorem lanes (valid : Valid s L) (start : Usize) (d : Slice F128)
    (fit : start.val + d.val.length ≤ 128) :
    Switch.lane_table s start d ⦃ tab => Evaluates tab
      (weighted L d.val.length (lookup d.val) (traceWeight start.val)) ⦄ := by
  unfold Switch.lane_table
  apply table valid _ _ _ _ _
  intro i hi
  change CoreOpsFunctionFnTupleUsizePairF128F128.call (d,s,start) i
    ⦃ p => p = (lookup d.val i.val,traceWeight start.val i.val) ⦄
  simp only [CoreOpsFunctionFnTupleUsizePairF128F128.call]
  step as ⟨u,hu⟩
  step as ⟨j,hj⟩
  step as ⟨v,hv⟩
  rw [hu,hv,traceWeight,← valid.trace,← hj,Convolution.get (by scalar_tac),
    Convolution.get (by scalar_tac)]
  exact ⟨rfl,rfl⟩

def frameWeight (first : ℕ) (h high : List F128) (i : ℕ) :=
  lookup h ((first+i)/high.length) * lookup high ((first+i)%high.length)

open Switch.invocation_table.closure.Insts in
theorem invocations (valid : Valid s L) (first : Usize) (alpha h high : Slice F128)
    (positive : 0 < high.val.length)
    (fit : first.val + alpha.val.length ≤ h.val.length * high.val.length)
    (room : first.val + alpha.val.length ≤ Usize.max) :
    Switch.invocation_table s first alpha h high ⦃ tab => Evaluates tab
      (weighted L alpha.val.length (lookup alpha.val) (frameWeight first.val h.val high.val)) ⦄ := by
  unfold Switch.invocation_table
  apply table valid _ _ _ _ _
  intro i hi
  change CoreOpsFunctionFnTupleUsizePairF128F128.call (first,alpha,h,high) i
    ⦃ p => p = (lookup alpha.val i.val,frameWeight first.val h.val high.val i.val) ⦄
  simp only [CoreOpsFunctionFnTupleUsizePairF128F128.call]
  step as ⟨addr,ha⟩
  step as ⟨u,hu⟩
  step as ⟨j,hj⟩
  have small : j.val < h.val.length := by
    rw [hj]
    apply (Nat.div_lt_iff_lt_mul positive).mpr
    scalar_tac
  step as ⟨v,hv⟩
  step as ⟨k,hk⟩
  have rem : k.val < high.val.length := by rw [hk]; exact Nat.mod_lt _ positive
  step as ⟨z,hz⟩
  rw [mul_ok,bind_ok,spec_ok,hu,hv,hz,← Convolution.get,← Convolution.get,← Convolution.get,
    hj,hk,ha]
  rfl

end Ironwood.Verifier.Rust.Native.SwitchBasis
