import Rust.Anchors
import Rust.Begin

/-! Production binding of the initial root and the two anchor answers. -/
noncomputable section
namespace Ironwood.Verifier.Rust.First
open Aeneas Aeneas.Std Result WP
open epoch_joinsplit epoch_joinsplit.field.gf128 epoch_joinsplit.transcript
open epoch_joinsplit.outer.exchange epoch_joinsplit.outer.protocol
open Ironwood.Boundary FieldStream
open Draw (bind_eq_ok post)
open Anchors (Values)
open Framing (keyOracle)
open EntryCodec (Live)
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

def Tracks (s : Channel.State) (c : Live) :=
  Framing.Stored s c.channel ∧ c.oracle = s.calls

variable (f : Channel.Table) {s : Channel.State} {c : Live}
    (stored : Tracks s c)

abbrev methods := OracleChannel.Insts.Epoch_joinsplitTranscriptVerifierChannel (keyOracle f)

include stored in
theorem root (x : Aeneas.Std.Array U8 32#usize) :
    OracleChannel.observe_digest (keyOracle f) c x ⦃ out =>
      Tracks (Channel.absorb f s (Framing.bytes x.val)) out ⦄ := by
  unfold OracleChannel.observe_digest OracleChannel.observe_bytes
  step
  rw [stored.2]
  apply WP.spec_bind (Framing.absorb_eq f stored.1 _)
  rintro ⟨ch,t⟩ h
  apply (WP.spec_ok _).mpr
  rw [s_post,Array.val_to_slice] at h
  exact h

include stored in
theorem observe (x : Slice F128) :
    (methods f).observe_slice c x ⦃ out =>
      Tracks (Channel.absorb f s (Entry.fields x.val)) out ⦄ := by
  simp only [
    OracleChannel.Insts.Epoch_joinsplitTranscriptVerifierChannel.observe_slice,stored.2]
  apply WP.spec_bind (Framing.fields_loop f stored.1 x)
  rintro ⟨ch,t⟩ h
  exact (WP.spec_ok _).mpr h

def request (s : Channel.State) := Channel.block s 0 0
def batch (s : Channel.State) := stream f (request s) 10
def drawn (s : Channel.State) :=
  Channel.empty (batch f s 0).1 (Cursor.trace s.calls (request s) 11)

include stored in
theorem plain {v : Values} {after : Live}
    (run : (methods f).verify_and_sample_vec c 0#u64 0#u32 40#usize =
      ok (.Ok v,after)) :
    v.val = List.ofFn (FieldTrial.output false (batch f s) 40#usize (by decide)) ∧
    Tracks (drawn f s) after := by
  simp [unfiltered,
    OracleChannel.Insts.Epoch_joinsplitTranscriptVerifierChannel.verify_and_sample_filtered_vec,
    stored.2] at run
  obtain ⟨⟨res,ch,t⟩,trial,run⟩ := bind_eq_ok run
  cases Result.ok_injective run
  obtain ⟨_,_,items,_,kept,calls⟩ :=
    Draw.verified_fields f stored.1 0#u64 _ 0#u32 (by decide) _ 40#usize _ 10
      (by decide) (by decide) trial
  exact ⟨items,by rw [calls] at kept; exact kept,calls⟩

def coords (p : Fin 2 → (Fin 4 → F128) × (Fin 16 → F128)) (i : Fin 2) :=
  List.ofFn (p i).1 ++ List.ofFn (p i).2

theorem split (x : Fin 40 → F128) (i : Fin 2) :
    ((List.ofFn x).drop (i.val * 20)).take 20 = coords (Entry.pins x) i := by
  fin_cases i <;> rfl

include stored in
theorem points {ps : alloc.vec.Vec Values} {after : Live}
    (run : sample_points (methods f) c 2#usize 20#usize = ok (.Ok ps,after)) :
    ps.val.map alloc.vec.Vec.val = List.ofFn (coords (Entry.entrySplit (batch f s)).2.1) ∧
    Tracks (drawn f s) after := by
  unfold sample_points at run
  obtain ⟨n,mul,run⟩ := bind_eq_ok run
  have eq : n = 40#usize := post (P := fun t => t = 40#usize) mul (by step; scalar_tac)
  subst n
  obtain ⟨⟨res,ch⟩,trial,run⟩ := bind_eq_ok run
  cases res with
  | Err e =>
    obtain ⟨_,_,run⟩ := bind_eq_ok run
    cases Result.ok_injective run
  | Ok v =>
    obtain ⟨out,pack,run⟩ := bind_eq_ok run
    cases Result.ok_injective run
    obtain ⟨items,kept⟩ := plain f stored trial
    have len : v.val.length = 2 * 20 := by rw [items,List.length_ofFn]; rfl
    obtain ⟨size,order⟩ := post pack (Anchors.sample_points_loop_eq _ _ _ len)
    refine ⟨?_,kept⟩
    apply List.ext_getElem
    · rw [List.length_map,List.length_ofFn]; exact size
    intro i hi hj
    rw [List.getElem_map,List.getElem_ofFn,order,items,← Replay.first]
    exact split _ ⟨i,by simpa using hj⟩

def header (s : Channel.State) (a : Recovery.Frame) :=
  Channel.absorb f s (Entry.commitmentBytes a.commitment)

def pins (s : Channel.State) (a : Recovery.Frame) :=
  (Entry.entrySplit (batch f (header f s a))).2.1

def state (s : Channel.State) (a : Recovery.Frame) :=
  Channel.absorb f (drawn f (header f s a)) (Entry.fields (Entry.answers a.answers))

def Bound (a : Recovery.Frame) (p : Entry.Pins) (e : VerifiedEntry) :=
  Framing.bytes e.root.val = Entry.rootBytes a.commitment.digest ∧
    ∃ ps : List Values, ps.map alloc.vec.Vec.val = List.ofFn (coords p) ∧
      e.anchors.val = List.zipWith outer.probes.Evaluation.mk ps (Entry.answers a.answers)

include stored in
theorem bind (stage : outer.Stage) (anchors : stage.anchors = 2#usize)
    (dim : stage.dim ⦃ t => t.val = 20 ⦄) {a : Recovery.Frame}
    {mid : Live} (scalar : (methods f).observe c (Recovery.value a.commitment.basis) = ok mid)
    {x : Aeneas.Std.Array U8 32#usize} (hx : Framing.bytes x.val = Entry.rootBytes a.commitment.digest)
    {ys : Values} (hy : ys.val = Entry.answers a.answers)
    {e : VerifiedEntry} {after : Live}
    (run : VerifiedEntry.bind (keyOracle f) x ys mid stage = ok (.Ok e,after)) :
    Bound a (pins f s a) e ∧ Tracks (state f s a) after := by
  unfold VerifiedEntry.bind at run
  obtain ⟨_,_,run⟩ := bind_eq_ok run
  obtain ⟨ch,obs,run⟩ := bind_eq_ok run
  let b := Recovery.value a.commitment.basis
  change VerifierChannel.observe.default (methods f) c b = _ at scalar
  unfold VerifierChannel.observe.default at scalar
  obtain ⟨bs,hs,scalar⟩ := bind_eq_ok scalar
  have inputs : bs.val = [b] := by
    have val := post (P := fun t => t = (Aeneas.Std.Array.make 1#usize [b]).to_slice)
      hs (by step; assumption)
    simp [val,Array.val_to_slice,Array.make_val]
  have base := post scalar (observe f stored bs)
  have h := post obs (root f base x)
  rw [hx,← Channel.append,inputs] at h
  simp only [Entry.fields,b,Recovery.value,List.flatMap_cons,List.flatMap_nil,
    List.append_nil,Equiv.apply_symm_apply] at h
  rw [anchors] at run
  obtain ⟨d,heq,run⟩ := bind_eq_ok run
  have eq : d = 20#usize := UScalar.eq_of_val_eq (post (P := fun t => t.val = 20) heq dim)
  subst d
  obtain ⟨⟨res,mid⟩,take,run⟩ := bind_eq_ok run
  cases res with
  | Err err =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
  | Ok ps =>
    obtain ⟨coordsEq,kept⟩ := points f h take
    simp [core.result.Result.Insts.CoreOpsTry.branch] at run
    obtain ⟨out,absorb,run⟩ := bind_eq_ok run
    obtain ⟨values,pack,run⟩ := bind_eq_ok run
    cases Result.ok_injective run
    have size := congrArg List.length coordsEq
    simp only [List.length_map,List.length_ofFn] at size
    have len : ps.val.length = ys.val.length := by simp [hy,Entry.answers,size]
    have eq := post pack (Anchors.evaluations ps ys len)
    have final := post absorb (observe f kept ys.deref)
    have val : ys.deref.val = ys.val := by simp [alloc.vec.Vec.deref]
    rw [hy] at eq
    rw [val,hy] at final
    exact ⟨⟨hx,_,coordsEq,eq⟩,final⟩

theorem floor_log {v : Usize} {n : ℕ} (k : v.val = 2^n) :
    outer.floor_log2 v ⦃ t => t.val = n ⦄ := by
  have pow : 0 < 2^n := Nat.two_pow_pos n
  have fit : n ≤ Usize.max := by
    have := Nat.lt_two_pow_self (n := n)
    scalar_tac
  unfold outer.floor_log2 outer.floor_log2_loop
  step
  apply loop.spec_decr_nat (fun z => n - z.2.val)
    (fun z => z.2.val ≤ n ∧ z.1.val = 2^(n-z.2.val))
  · rintro ⟨a,b⟩ ⟨le,eq⟩
    dsimp only at le eq
    simp only [outer.floor_log2_loop.body]
    split
    · rename_i gt
      have lt : b.val < n := by
        by_contra! bad
        rw [Nat.sub_eq_zero_of_le bad,pow_zero] at eq
        scalar_tac
      have width : 1 < System.Platform.numBits := by
        rcases System.Platform.numBits_eq with w|w <;> omega
      step
      step
      refine ⟨by scalar_tac,?_,by scalar_tac⟩
      rw [n1_post,k1_post,Nat.shiftRight_eq_div_pow,eq]
      rw [show n-b.val = (n-(b.val+1))+1 by omega,pow_succ,pow_one,Nat.mul_div_cancel _ (by decide)]
    · rename_i gt
      simp only [spec_ok]
      by_contra bad
      have lt : 2^0 < 2^(n-b.val) := Nat.pow_lt_pow_right (by decide) (by omega)
      rw [pow_zero] at lt
      scalar_tac
  · simpa using k

/-- For all three RS stages the dimension is log₂(k) plus the number
of fresh rounds. The proof only needs a power of two and room for the sum. -/
theorem dimension (stage : outer.Stage) (n : ℕ) (k : stage.k.val = 2^n)
    (fit : n + stage.fresh.val.length ≤ Usize.max) :
    stage.dim ⦃ dim => dim.val = n + stage.fresh.val.length ⦄ := by
  unfold outer.Stage.dim
  step with floor_log k
  step
  scalar_tac

def Parameters (k : outer.Key) : Prop :=
  ∀ e, k.encoders.index_usize 0#usize = ok e →
    e.shape.anchors = 2#usize ∧ e.shape.k.val = 65536 ∧ e.shape.fresh.val.length = 4

include stored in
theorem bind_first {k : outer.Key} (config : Parameters k)
    {input a r frame} (parsed : EntryCodec.Decoded input a r frame)
    {e : VerifiedEntry} {after : Live}
    {mid : Live} (scalar : (methods f).observe c frame.z = ok mid)
    (run : Key.bind_first (keyOracle f) k frame.root frame.answers mid = ok (.Ok e,after)) :
    Bound a (pins f s a) e ∧ Tracks (state f s a) after := by
  unfold Key.bind_first at run
  obtain ⟨xs,slice,run⟩ := bind_eq_ok run
  obtain ⟨ys,copy,run⟩ := bind_eq_ok run
  obtain ⟨enc,read,run⟩ := bind_eq_ok run
  obtain ⟨count,width,rounds⟩ := config enc read
  have dim := dimension enc.shape 16 width (by rw [rounds]; scalar_tac)
  rw [rounds] at dim
  have eq := post copy (Anchors.copy xs)
  have src : xs = frame.answers.to_slice := post (P := fun t => t = frame.answers.to_slice)
    slice (by step; assumption)
  rw [src,Array.val_to_slice,parsed.answers] at eq
  rw [parsed.basis] at scalar
  exact bind f stored _ count dim (a := a) scalar parsed.root eq run

open Drift

attribute [local irreducible] Drift.Table.play Channel.log Raw.program Channel.receive Channel.absorb

private theorem buffered (cv : Security.Digest) (p : Entry.Pins)
    (n : BitVec 64) (ys : Channel.Bytes) (fits : ys.length ≤ 64)
    (calls : List Security.Key) {l : Log Raw.O} (ok : Sampling.Consistent f l) :
    Drift.Table.play f (Raw.program (Channel.receive (Entry.innerGame n p) (Channel.empty cv) ys))
      (Channel.log f l calls) =
    Drift.Table.play f (Raw.program (Entry.innerGame n p (Channel.absorb f (Channel.empty cv calls) ys)))
      (Channel.log f l (Channel.absorb f (Channel.empty cv calls) ys).calls) := by
  have step := Channel.receive_eq f (Entry.innerGame n p) (Channel.empty cv) ys
    (Channel.consistent f ok calls)
  rw [Channel.chunk _ _ _ (by simpa [Channel.empty])] at step
  rw [Channel.chunk _ _ _ (by simpa [Channel.empty])]
  simp only [Channel.empty,List.nil_append,Channel.log,List.foldl_nil,Entry.innerGame,
    Channel.block] at step ⊢
  exact step

/-- Continuing the raw game after the first binding only needs the
buffered answers, points and complete first-answer history. -/
theorem play (s : Channel.State) (a : Recovery.Frame)
    {l : Log Raw.O} (ok : Sampling.Consistent f l) :
    Drift.Table.play f (Raw.program (Channel.receive
      (Entry.firstGame (Entry.nonce a) (Entry.fields (Entry.answers a.answers)))
      s (Entry.commitmentBytes a.commitment))) (Channel.log f l s.calls) =
    Drift.Table.play f (Raw.program (Entry.innerGame (Entry.nonce a) (pins f s a) (state f s a)))
      (Channel.log f l (state f s a).calls) := by
  rw [Channel.receive_eq _ _ _ _ ok]
  unfold Entry.firstGame
  rw [read_eq _ _ _ _ _ (Channel.consistent f ok _),trace_eq,← List.range_eq_range']
  have eq : (fun i : Fin 11 => f (key (request (header f s a)) (0+i.val))) =
      batch f (header f s a) := by funext i; simp [batch,stream]
  simp only [header,request] at eq
  rw [eq]
  have same (l : Log Raw.O) (u v : List Security.Key) :
      Channel.log f (Channel.log f l u) v = Channel.log f l (u ++ v) := by
    simp only [Channel.log,List.foldl_append]
  rw [same]
  exact buffered f (batch f (header f s a) 0).1 (pins f s a) (Entry.nonce a)
    (Entry.fields (Entry.answers a.answers)) (by rw [Entry.fields_eq,Entry.answer_len]; decide)
    (drawn f (header f s a)).calls ok

end Ironwood.Verifier.Rust.First
