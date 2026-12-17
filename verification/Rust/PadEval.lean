import Rust.PadArrays

/-! The translated pad path reads exactly the application slots. -/
noncomputable section
namespace Ironwood.Verifier.Rust.PadSum
open Aeneas Aeneas.Std Result WP
open epoch_joinsplit epoch_joinsplit.field.gf128 composition.bridge composition.layout
open Ironwood.Composition DriftLab
open Native (mac mul_ok xor_eq)
set_option maxHeartbeats 1500000
set_option maxRecDepth 6500

structure Placed (l : CompositionLayout) (L : Layout) : Prop where
  depth : l.log_block_size.val = 13
  a : l.addr_pad_a.val = address L.pads.a
  b : l.addr_pad_b.val = address L.pads.b
  helpers : l.helpers.val.map UScalar.val = [L.r,L.s,L.c].map address
  frob : l.addr_pad_frob.val.map UScalar.val = (Driver.flatten 7 L.pads.frob).map address
  skip : l.addr_pad_skip.val.map UScalar.val = (List.ofFn L.pads.skip).map address
  rounds : l.addr_pad_sumcheck.val.map (Prod.map UScalar.val UScalar.val) =
    (Driver.flatten 21 L.pads.rounds).map (Prod.map address address)

def total (L : Layout) (v : Word) (b : Batched) :=
  let p := b.base
  (p.l_a + b.d*p.lambda) * get v L.pads.a +
  (p.l_b + b.responses.y) * get v L.pads.b +
  (terms v (Driver.flatten 7 L.pads.frob) (switchWeights b.a p.rho.val p.roots.val)).sum +
  (terms v [L.r,L.s,L.c] [b.a*b.u,b.d*b.u^2,b.u^2]).sum +
  (terms v (List.ofFn L.pads.skip) p.l_skip.val).sum +
  (pairs v (Driver.flatten 21 L.pads.rounds) p.l_sumcheck.val).sum

theorem eval {l : CompositionLayout} {L : Layout} (place : Placed l L)
    {h eq : Slice F128} {word coeff : ℕ → F128}
    (hw : MaskRuns.Values h 128 word) (he : MaskRuns.Values eq 8192 coeff)
    (b : Batched) (same : l.addr_pad_sumcheck.len = b.base.l_sumcheck.len) :
    b.eval_pads_and_helpers l h eq ⦃ y => y =
      total L (fun i j => MaskRuns.pull word coeff (Commitment.Address.flat i j)) b ⦄ := by
  unfold Batched.eval_pads_and_helpers
  apply spec_bind (Native.powerOfTwo _ (by rw [place.depth]; decide))
  intro n hn
  rw [place.depth] at hn
  step as ⟨mask,hm⟩
  have read := reads hw he place.depth (show mask.val = 8191 by omega)
  apply spec_bind Native.empty
  intro s init
  rw [Native.sq_ok,bind_ok,mul_ok,bind_ok,xor_eq,bind_ok]
  apply spec_bind (read.atSlot _ _ place.a)
  rintro _ rfl
  apply spec_bind (mac init _ _)
  intro s₁ h₁
  rw [xor_eq,bind_ok]
  apply spec_bind (read.atSlot _ _ place.b)
  rintro _ rfl
  apply spec_bind (mac h₁ _ _)
  intro s₂ h₂
  apply spec_bind (switches read _ _ _ _ place.frob h₂)
  intro s₃ h₃
  rw [mul_ok,bind_ok,mul_ok,bind_ok]
  apply spec_bind (helpers read _ _ place.helpers h₃)
  intro s₄ h₄
  apply spec_bind (skip read _ _ place.skip h₄)
  intro s₅ h₅
  rw [massert,ite_eq_left same,bind_ok]
  apply spec_bind (rounds read _ _ place.rounds same h₅)
  intro s₆ h₆
  apply spec_mono (Native.finish h₆)
  intro y eq
  rw [eq,zero_add]
  rfl

private theorem length {α : Type} (n : ℕ) (p : Messages α n) :
    (Driver.flatten n p).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Driver.flatten,List.length_cons,ih]

theorem evaluated {l : CompositionLayout} {L : Layout} (place : Placed l L)
    {port t schedule vc batch alpha}
    (rep : BridgeProof.Represents port t schedule vc batch alpha)
    {h rs : Slice F128} (hw : h.val.length = 128) (depth : rs.val.length = 13)
    {tbl} (weights : epoch_joinsplit.eq.eq_table_boolean rs = ok tbl) :
    vc.batch.eval_pads_and_helpers l h tbl.deref
      ⦃ y => y = total L (Fold.pulledTable h.val rs.val) vc.batch ⦄ := by
  have same : l.addr_pad_sumcheck.len = vc.batch.base.l_sumcheck.len := by
    apply UScalar.eq_of_val_eq
    change l.addr_pad_sumcheck.val.length = vc.batch.base.l_sumcheck.val.length
    have sz := congrArg List.length place.rounds
    rw [List.length_map,List.length_map,length] at sz
    rw [rep.base.l_sumcheck,List.length_map,length,sz]
  have values := Draw.post weights (Native.Equality.table rs (Native.lookup rs.val)
    (by omega) (fun i hi => by simp [Native.lookup,List.getElem?_eq_getElem hi]))
  rw [depth] at values
  apply eval place (word := Native.lookup h.val) (coeff := Native.Equality.weight
    (Native.lookup rs.val) 13) _ _ _ same
  · exact ⟨hw,fun i hi => by simp [Native.lookup,List.getElem?_eq_getElem hi]⟩
  · have data : tbl.deref.val = tbl.val := by simp [alloc.vec.Vec.deref]
    constructor
    · rw [data]; exact values.1
    · rw [data]; exact values.2

end Ironwood.Verifier.Rust.PadSum
