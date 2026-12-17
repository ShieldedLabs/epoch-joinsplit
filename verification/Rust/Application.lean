import Rust.Verification

/-! The remaining deterministic circuit obligation. It has no compressed
history, oracle, proof, acceptance flag or extraction hypothesis. -/
noncomputable section
namespace Ironwood.Verifier.Rust
open Aeneas Aeneas.Std Result
open epoch_joinsplit epoch_joinsplit.field.gf128 composition.bridge
open Ironwood.Boundary Ironwood.Composition
open Draw (bind_eq_ok post)
set_option maxHeartbeats 1100000
set_option maxRecDepth 7000
variable {C : R1CS.ChipCircuit} (d : Dimensions C) (L : Layout)
    {T : Type} (ev : CircuitEvaluation T) (circuit : T)

/-- The contraction is a pairing against the switched binary coefficients.
The input contains 13 public pairs, a column of length 128 and its 8192
weights. The head coefficient of a low coordinate is 1-r, the other r. -/
def CircuitPairing (privateAt : Fin N → Option Slot) : Prop :=
  ∀ (x : Security.Public) (t : InnerTape) (pads : Pads) (p : Expansion)
    (pub h eq : Slice F128) (rs : List F128) (term : F128),
  let I := binary d x
  let plan := t.plan I pads
  InnerAlgebraic.ExpansionMatches 17#usize t plan p →
  pub.val = List.ofFn (Statement.publicPair d x) →
  h.val.length = 128 → rs.length = 13 →
  MaskRuns.Values eq 8192 (Native.Equality.weight (Native.lookup rs) 13) →
  ev.contract circuit p.func p.rho pub h eq = ok term →
  term = pairing plan.coeff (PadSum.circuitWord privateAt I (Fold.pulledTable h.val rs) rs.prod)

theorem application (contract : CircuitPairing d ev circuit L.privateAt)
    {l} (place : PadSum.Placed l L)
    {b : Statement.Input} {w : Statement.Words} (parse : recovery.public_words b = ok w)
    {packed} (pack : r1cs.witness.pack_witness_f128 w.to_slice = ok packed)
    {t schedule vc batch alpha} (cross : BridgeProof.Represents 17#usize t schedule vc batch alpha)
    {pads} (plan : batch.response.plan = t.plan (binary d (Statement.bytes b)) pads)
    {h rs : alloc.vec.Vec F128} {tbl}
    (weights : epoch_joinsplit.eq.eq_table_boolean rs.deref = ok tbl)
    {linear} (run : eval_linear_terminal ev circuit l packed.deref vc.batch h.deref tbl.deref =
      ok linear) (depth : rs.val.length = 13) (size : h.val.length = 128) :
    linear = Fold.linearValue L (binary d (Statement.bytes b)) batch h.val rs.val := by
  unfold eval_linear_terminal at run
  obtain ⟨y,padRun,run⟩ := bind_eq_ok run
  obtain ⟨value,term,run⟩ := bind_eq_ok run
  rw [Native.xor_eq,ok.injEq] at run
  have hw : h.deref.val = h.val := by simp [alloc.vec.Vec.deref]
  have hr : rs.deref.val = rs.val := by simp [alloc.vec.Vec.deref]
  have path := (congrArg List.length hr).trans depth
  have native := post padRun (PadSum.evaluated place cross ((congrArg List.length hw).trans size)
    path weights)
  have input := post pack (Statement.packed_statement d b w parse)
  have publicData : packed.deref.val = List.ofFn (Statement.publicPair d (Statement.bytes b)) :=
    by simpa [alloc.vec.Vec.deref] using input
  have eq := post weights (Native.Equality.table rs.deref (Native.lookup rs.val)
    (by omega) (by rw [hr]; intro i hi; simp [Native.lookup,List.getElem?_eq_getElem hi]))
  rw [path] at eq
  have table : MaskRuns.Values tbl.deref 8192 (Native.Equality.weight (Native.lookup rs.val) 13) := by
    have data : tbl.deref.val = tbl.val := by simp [alloc.vec.Vec.deref]
    constructor
    · rw [data]; exact eq.1
    · rw [data]; exact eq.2
  have app := contract _ t pads vc.batch.base _ _ _ _ _ (plan ▸ cross.base)
    publicData ((congrArg List.length hw).trans size) depth table term
  rw [← plan,hw] at app
  rw [← run,native,PadSum.total_eq _ _ cross,hw,hr,app,PadSum.linear]

end Ironwood.Verifier.Rust
