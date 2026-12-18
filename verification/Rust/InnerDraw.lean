import Rust.First
import Boundary.Compression.InnerGame

/-! Successful tagged draws in the production channel. Every replay starts
from the incoming history, which may already contain the entire request. -/
noncomputable section
namespace Ironwood.Verifier.Rust.InnerDraw
open Aeneas Aeneas.Std Result WP Drift
open epoch_joinsplit.transcript epoch_joinsplit.field.gf128
open Ironwood.Boundary FieldStream Simulator Simulator.Flow
open Ironwood.Security (Game Digest)
open FieldTrial (output count)
open EntryCodec (Live)
open First (methods Tracks)
open Draw (bind_eq_ok post)
open scoped Classical
set_option maxRecDepth 6000
set_option maxHeartbeats 1000000

def width : Stage → U32
  | .init => 5#u32
  | .skip => 8#u32
  | .step _ => 6#u32
  | .mix | .frob _ => 4#u32

def fields : Stage → Usize
  | .init => 14#usize
  | .mix => 3#usize
  | _ => 1#usize

theorem bits (s : Stage) : (width s).val = s.bits := by cases s <;> rfl
theorem size (s : Stage) : (fields s).val = s.count := by cases s <;> rfl

theorem enough (s : Stage) : (fields s).val*2 ≤ front (decide (width s > 0#u32)) + s.more*8 := by
  have pos : width s > 0#u32 := by cases s <;> simp only [width] <;> decide
  rw [decide_eq_true pos,size]
  cases s <;> simp only [Stage.count,Stage.more] <;> decide

theorem total (s : Stage) :
    count (decide (width s > 0#u32)) (fields s).val = s.more + 1 := by
  have pos : width s > 0#u32 := by cases s <;> simp only [width] <;> decide
  rw [decide_eq_true pos,size]
  cases s <;> simp only [Stage.count,Stage.more] <;> decide

theorem coins (s : Stage) (f : Channel.Table) (b : Block) :
    List.ofFn (output (decide (width s > 0#u32)) (stream f b s.more) (fields s) (enough s)) =
      List.ofFn (s.coins f b).2 := by
  cases s <;> rfl

def Clean (cv : Digest) (c : Live) :=
  Framing.Stored (Channel.empty cv c.oracle) c.channel

def play (f : Channel.Table) (l : Log Raw.O) (c : Live) (g : Game Bool) :=
  Drift.Table.play f (Raw.program g) (Channel.log f l c.oracle)

variable (f : Channel.Table)

theorem vector (stage : Stage) {s : Channel.State} {c after : Live}
    (stored : Tracks s c) (room : s.pending.length ≤ 56)
    {n : U64} {i : UInt16} (eq : n.val = i.toNat)
    {A : Type} {pred : core.ops.function.Fn A (Slice F128) Bool}
    {a : A} {v : alloc.vec.Vec F128}
    (run : (methods f).verify_and_sample_filtered_vec pred c n (width stage)
      core.num.U64.MAX (fields stage) a = ok (.Ok v,after)) :
    let b := Tagged.block stage s i
    v.val = List.ofFn (stage.coins f b).2 ∧ pred.call a v.deref = ok true ∧
    Tagged.good stage (f (key b 0)) ∧ Clean (Bridge.resume f b) after ∧
    after.oracle = s.calls ++ counters b stage.more := by
  intro b
  simp [OracleChannel.Insts.Epoch_joinsplitTranscriptVerifierChannel.verify_and_sample_filtered_vec,
    stored.2] at run
  obtain ⟨⟨res,ch,t⟩,trial,run⟩ := bind_eq_ok run
  cases Result.ok_injective run
  have le : (width stage).val ≤ 64 := by rw [bits]; exact stage.fits
  have bound : stage.more+1 < 2^64 := by cases stage <;> norm_num [Stage.more]
  obtain ⟨_,paid,items,accepted,kept,calls⟩ :=
    Draw.verified_fields f stored.1 n _ (width stage) le pred _ a _ bound (enough stage) trial
  have same : Channel.prepare f s (width stage).val = s := by
    simp [Channel.prepare,not_lt.mpr room]
  have nonce : n.bv = i.toBitVec.setWidth 64 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_setWidth_of_le (by decide)]
    exact eq
  have request : Draw.request f s n (width stage) = b := by
    rw [Draw.request,same,bits,nonce]; rfl
  rw [request,bits] at paid
  rw [request,coins] at items
  rw [request] at kept
  rw [request,same,total] at calls
  exact ⟨items,accepted,paid,kept,calls⟩

theorem prepend (prior : List Security.Key) (s : Channel.State) (xs : Channel.Bytes) :
    Channel.absorb f {s with calls := prior ++ s.calls} xs =
      let t := Channel.absorb f s xs
      {t with calls := prior ++ t.calls} := by
  induction xs generalizing s with
  | nil => rfl
  | cons x xs ih =>
    have step : Channel.feed f {s with calls := prior ++ s.calls} x =
        {Channel.feed f s x with calls := prior ++ (Channel.feed f s x).calls} := by
      simp only [Channel.feed,Channel.room,Channel.compressBuffer,Channel.resume,Channel.input,
        Channel.empty]
      split <;> simp [List.append_assoc]
    simp only [Channel.absorb,List.foldl_cons,step]
    exact ih _

attribute [local irreducible] Drift.Table.play Channel.log Raw.program Channel.receive Channel.absorb

def Replays (stage : Stage) (cv : Digest) (c : Live) (xs : List F128) (i : UInt16)
    (d : Digest) (after : Live) (ys : Fin stage.count → F128) :=
  ∀ (next : Tagged.Next stage) l, Sampling.Consistent f l →
    play f l c (Tagged.game stage cv (Entry.fields xs) i next) =
      play f l after (next d ys)

theorem send (stage : Stage) {cv : Digest} {c mid after : Live} (clean : Clean cv c)
    {xs : Slice F128} (obs : (methods f).observe_slice c xs = ok mid)
    (room : (Channel.absorb f (Channel.empty cv) (Entry.fields xs.val)).pending.length ≤ 56)
    {n : U64} {i : UInt16} (eq : n.val = i.toNat)
    {A : Type} {pred : core.ops.function.Fn A (Slice F128) Bool}
    {a : A} {v : alloc.vec.Vec F128}
    (run : (methods f).verify_and_sample_filtered_vec pred mid n (width stage)
      core.num.U64.MAX (fields stage) a = ok (.Ok v,after)) :
    ∃ d ys, v.val = List.ofFn ys ∧ pred.call a v.deref = ok true ∧
      Clean d after ∧ Replays f stage cv c xs.val i d after ys := by
  have start : Tracks (Channel.empty cv c.oracle) c := ⟨clean,rfl⟩
  have h := post obs (First.observe f start xs)
  have init : Channel.empty cv c.oracle =
      {Channel.empty cv with calls := c.oracle ++ (Channel.empty cv).calls} := by simp [Channel.empty]
  rw [init] at h
  erw [prepend f c.oracle (Channel.empty cv)] at h
  obtain ⟨values,accepted,paid,kept,calls⟩ := vector f stage h room eq run
  let t := Channel.absorb f (Channel.empty cv) (Entry.fields xs.val)
  let b := Tagged.block stage t i
  change Tagged.good stage (f (key b 0)) at paid
  refine ⟨Bridge.resume f b,(stage.coins f b).2,values,accepted,kept,?_⟩
  intro next l ok
  unfold play Tagged.game
  have prior := Channel.consistent f ok c.oracle
  have nil : Channel.log f (Channel.log f l c.oracle) (Channel.empty cv).calls = Channel.log f l c.oracle := by simp [Channel.log,Channel.empty]
  rw [← nil]
  rw [Channel.receive_eq _ _ _ _ prior,
    Tagged.draw_eq _ _ _ _ (Channel.consistent f prior _),ite_eq_left paid,calls]
  simp only [recorded,Channel.log,List.foldl_append]
  rfl

theorem initial (a : Recovery.Frame) (p : Entry.Pins) {s : Channel.State} {c after : Live}
    (stored : Tracks s c) (room : s.pending.length ≤ 56)
    {n : U64} (eq : n.val = (a.nonces 0).toNat) {v : alloc.vec.Vec F128}
    (run : (methods f).verify_and_sample_vec c n 5#u32 14#usize = ok (.Ok v,after)) :
    ∃ (d : Digest) (ys : Fin 14 → F128), v.val = List.ofFn ys ∧ Clean d after ∧
      ∀ l, Sampling.Consistent f l →
      Drift.Table.play f (Raw.program (Entry.innerGame (Entry.nonce a) p s)) (Channel.log f l s.calls) =
        (Channel.log f l after.oracle,some (d,p,Entry.high ys)) := by
  change VerifierChannel.verify_and_sample_vec.default (methods f) _ _ _ _ = _ at run
  simp only [VerifierChannel.verify_and_sample_vec.default,unfiltered,bind_ok] at run
  obtain ⟨values,_,paid,kept,calls⟩ := vector f .init stored room eq run
  let b := Channel.block s 5 (Entry.nonce a)
  refine ⟨Bridge.resume f b,(Stage.init.coins f b).2,values,kept,?_⟩
  intro l ok
  have legal : ¬ (Entry.nonce a).toNat ≥ 2^64-1 := by
    rw [Entry.nonce,BitVec.toNat_setWidth_of_le (by decide)]
    have hi := (a.nonces 0).toBitVec.isLt
    omega
  have tag : (Query.eight (stream f b 4 0) 7).val < 2^59 := paid
  rw [Entry.inner_eq _ _ _ _ ok,Entry.result,ite_eq_right legal,ite_eq_left tag,calls]
  rfl

theorem room (cv : Digest) (xs : List F128) (short : xs.length ≤ 3) :
    (Channel.absorb f (Channel.empty cv) (Entry.fields xs)).pending.length ≤ 56 := by
  rw [Channel.chunk _ _ _ (by simp [Channel.empty,fields_len]; omega)]
  simp [Channel.empty,fields_len]
  omega

theorem skip_room (cv : Digest) (msg : Skip) :
    (Channel.absorb f (Channel.empty cv) (Entry.fields (List.ofFn msg))).pending.length ≤ 56 := by
  rw [skip_absorb]
  simp [trailer,fields_len]

end Ironwood.Verifier.Rust.InnerDraw
