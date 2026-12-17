import Rust.InnerDraw
import Boundary.Compression.BridgeGame

/-! Identify the four bridge requests in the same compression table
used by the prefix. All pending messages fit in one block. -/
noncomputable section
namespace Ironwood.Verifier.Rust.BridgeDraw
open Aeneas Aeneas.Std Result WP
open epoch_joinsplit epoch_joinsplit.field.gf128 epoch_joinsplit.transcript
open Ironwood.Boundary FieldStream Simulator Simulator.Flow
open First (methods Tracks)
open InnerDraw (Clean)
open EntryCodec (Live)
open Draw (bind_eq_ok post)
open Anchors (Values)
open Ironwood.Security (Digest)
set_option maxRecDepth 6000
set_option maxHeartbeats 1200000

variable (f : Channel.Table) {c mid after : Live}

def Advanced (b : Block) (m : ℕ) (c after : Live) :=
  Clean (Bridge.resume f b) after ∧ after.oracle = c.oracle ++ counters b m

private theorem observe {cv : Digest} (clean : Clean cv c)
    {s : Slice F128} {xs : List F128} (msg : s.val = xs) (short : xs.length ≤ 3)
    (obs : (methods f).observe_slice c s = ok mid) :
    Tracks ⟨cv,Entry.fields xs,c.oracle⟩ mid := by
  have start : Tracks (Channel.empty cv c.oracle) c := ⟨clean,rfl⟩
  have h := post obs (First.observe f start s)
  rw [msg,Channel.chunk _ _ _ (by simp [Channel.empty,fields_len]; omega)] at h
  exact h

private theorem vector {cv : Digest} {xs : Channel.Bytes}
    (stored : Tracks ⟨cv,xs,c.oracle⟩ mid)
    (k : Usize) (m : ℕ) (fit : k.val*2 ≤ front false + m*8)
    (size : FieldTrial.count false k.val = m+1) (bound : m+1 < 2^64)
    {b : Block} (eq : Channel.block ⟨cv,xs,c.oracle⟩ 0 0 = b) {v : Values}
    (run : (methods f).verify_and_sample_vec mid 0#u64 0#u32 k = ok (.Ok v,after)) :
    v.val = List.ofFn (FieldTrial.output false (stream f b m) k fit) ∧ Advanced f b m c after := by
  subst b
  simp [unfiltered,
    OracleChannel.Insts.Epoch_joinsplitTranscriptVerifierChannel.verify_and_sample_filtered_vec,
    stored.2] at run
  obtain ⟨⟨res,ch,t⟩,trial,run⟩ := bind_eq_ok run
  cases Result.ok_injective run
  obtain ⟨_,_,items,_,kept,calls⟩ :=
    Draw.verified_fields f stored.1 0#u64 _ 0#u32 (by decide) _ k _ m bound fit trial
  change t = Cursor.trace c.oracle _ (FieldTrial.count false k.val) at calls
  rw [size] at calls
  exact ⟨items,kept,calls⟩

variable (a : Crossing.Input)

theorem response (clean : Clean a.cv c) {u : F128}
    (run : (methods f).verify_and_sample c 0#u64 0#u32 = ok (.Ok u,after)) :
    u = Crossing.u a f ∧ Advanced f (Crossing.start a) 0 c after := by
  change VerifierChannel.verify_and_sample.default (methods f) _ _ _ = _ at run
  simp only [VerifierChannel.verify_and_sample.default,unfiltered,bind_ok] at run
  obtain ⟨⟨r,ch⟩,trial,run⟩ := bind_eq_ok run
  cases r with
  | Err err =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
  | Ok v =>
    have plain : (methods f).verify_and_sample_vec c 0#u64 0#u32 1#usize = ok (.Ok v,ch) := by
      simpa [unfiltered] using trial
    obtain ⟨values,step⟩ := vector f (c := c) (cv := a.cv) (xs := []) ⟨clean,rfl⟩
      1#usize 0 (by decide) (by decide) (by decide) (b := Crossing.start a) rfl plain
    change v.val = [Crossing.u a f] at values
    simp [core.result.Result.Insts.CoreOpsTry.branch,alloc.vec.Vec.index_usize,values] at run
    exact ⟨run.1.symm,run.2 ▸ step⟩

private theorem two (z : Batch 0) :
    List.ofFn (FieldTrial.output false z 2#usize (by decide)) =
      [(Bridge.mixingSplit z).1.1,(Bridge.mixingSplit z).1.2] := by rfl

theorem mixing (clean : Clean (Bridge.resume f (Crossing.start a)) c)
    {s : Slice F128} (msg : s.val = [a.x,a.y])
    (obs : (methods f).observe_slice c s = ok mid) {v : Values}
    (run : (methods f).verify_and_sample_vec mid 0#u64 0#u32 2#usize = ok (.Ok v,after)) :
    v.val = [(Crossing.ad a f).1,(Crossing.ad a f).2] ∧ Advanced f (Crossing.j a f) 0 c after := by
  have h := observe f clean msg (by simp) obs
  obtain ⟨values,step⟩ := vector f h 2#usize 0 (by decide) (by decide) (by decide)
    (b := Crossing.j a f) (Prod.ext rfl (Bridge.pack_pair ..)) run
  exact ⟨values.trans (two _),step⟩

theorem weights (clean : Clean (Bridge.resume f (Crossing.j a f)) c)
    {schedule : outer.layout.MaskSchedule} (count : schedule.total_masks.val = 2248)
    {mw : outer.layout.MaskWeights}
    (run : outer.layout.MaskWeights.draw (methods f) schedule c = ok (.Ok mw,after)) :
    mw.schedule = schedule ∧ mw.weights.val = List.ofFn (Crossing.w a f) ∧
      Advanced f (Crossing.wKey a f) 562 c after := by
  unfold outer.layout.MaskWeights.draw at run
  obtain ⟨⟨r,ch⟩,trial,run⟩ := bind_eq_ok run
  cases r with
  | Err err =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
  | Ok v =>
    obtain ⟨cf,branch,run⟩ := bind_eq_ok run
    simp [core.result.Result.Insts.CoreOpsTry.branch] at branch
    subst cf
    obtain ⟨_,_,run⟩ := bind_eq_ok run
    cases Result.ok_injective run
    rw [show schedule.total_masks = 2248#usize from UScalar.eq_of_val_eq count] at trial
    obtain ⟨values,step⟩ := vector f (c := c) (cv := Bridge.resume f (Crossing.j a f)) (xs := [])
      ⟨clean,rfl⟩ 2248#usize 562 (by decide) (by decide) (by decide)
      (b := Crossing.wKey a f) rfl trial
    exact ⟨rfl,values,step⟩

theorem alpha (clean : Clean (Bridge.resume f (Crossing.wKey a f)) c)
    {s : Slice F128} (msg : s.val = [a.mu])
    (obs : (methods f).observe_slice c s = ok mid)
    {n : U64} (nonce : n.val = a.i.toNat) {v : Values}
    {A : Type} {pred : core.ops.function.Fn A (Slice F128) Bool} {x : A}
    (run : (methods f).verify_and_sample_filtered_vec pred mid n 8#u32 65536#u64
      1#usize x = ok (.Ok v,after)) :
    a.i.toNat < 2^16 ∧ (Crossing.result a f).1 = 0 ∧
      v.val = [(Crossing.result a f).2] ∧ Advanced f (Crossing.trial a f) 0 c after := by
  have h := observe f clean msg (by simp) obs
  simp [OracleChannel.Insts.Epoch_joinsplitTranscriptVerifierChannel.verify_and_sample_filtered_vec,
    h.2] at run
  obtain ⟨⟨res,ch,t⟩,trial,run⟩ := bind_eq_ok run
  cases Result.ok_injective run
  obtain ⟨legal,paid,items,_,kept,calls⟩ :=
    Draw.verified_fields f h.1 n _ 8#u32 (by decide) pred 1#usize x 0 (by decide) (by decide) trial
  have small : n.val < 2^16 := by
    simp [Draw.ValidNonce] at legal
    scalar_tac
  have bv : n.bv = a.i.toBitVec.setWidth 64 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_setWidth_of_le (by decide)]
    exact nonce
  let start : Channel.State := ⟨Bridge.resume f (Crossing.wKey a f),Entry.fields [a.mu],c.oracle⟩
  have prep : Channel.prepare f start (8#u32).val = start := by
    simp [Channel.prepare,start,fields_len]
  have req : Draw.request f start n 8#u32 = Crossing.trial a f := by
    rw [Draw.request,prep,bv]
    exact Prod.ext rfl (Bridge.tag_one ..)
  rw [req] at kept paid items calls
  rw [prep] at calls
  refine ⟨nonce ▸ small,?_,items,kept,calls⟩
  have hd := Simulator.divide_zero (by decide : 8 ≤ 64)
    (Query.eight (stream f (Crossing.trial a f) 0 0) 7)
  exact Fin.ext (hd.mpr paid)

end Ironwood.Verifier.Rust.BridgeDraw
