import Rust.Dispatch
import Boundary.Matched

/-! Apply the extracted prefix reader and continue at the returned
position. The outer call sites and seed derivation remain separate. -/
noncomputable section
namespace Ironwood.Verifier.Rust.EntryCodec
open Aeneas Aeneas.Std Result ControlFlow WP
open epoch_joinsplit.codec epoch_joinsplit.field.gf128 epoch_joinsplit.recovery
open epoch_joinsplit.transcript Ironwood.Boundary
open Framing (bytes)
set_option maxHeartbeats 1000000
set_option maxRecDepth 5000

theorem statement {C : R1CS.ChipCircuit} (d : Dimensions C) (b : Statement.Input) :
    public_words b ⦃ w =>
      Recovery.PublicPrefix (binary d (Statement.bytes b)) (Statement.limbs w) ∧
      Statement.limbs w = Entry.words (Statement.bytes b) ⦄ := by
  apply WP.spec_mono (WP.spec_and (Statement.publicPrefix d b) (Statement.refines b))
  intro w h
  refine ⟨h.1,?_⟩
  apply List.ext_getElem
  · simp [Statement.limbs,Entry.words]
  intro i _ hi
  simp only [Entry.words,List.length_ofFn] at hi
  simp only [Statement.limbs,List.getElem_map,Entry.words,List.getElem_ofFn]
  rw [h.2 ⟨i,hi⟩ (by simp; omega)]

structure Message where
  root : Aeneas.Std.Array U8 32#usize
  values : Slice F128
  inner : epoch_joinsplit.inner.InnerProof
  responses : epoch_joinsplit.composition.bridge.Responses
  rest : WireReader

abbrev Message.n (m : Message) := m.inner.nonces.init_nonce

def read (after : WireReader) (inner : epoch_joinsplit.inner.InnerProof)
    (responses : epoch_joinsplit.composition.bridge.Responses) (dst : Slice F128) :
    Result (Option Message) := do
  let (dr,r) ← WireReader.read_digest after
  match dr with
  | .Err _ => ok none
  | .Ok root =>
    let (yes,rest,xs) ← read_fields r dst
    if yes then ok (some ⟨root,xs,inner,responses,rest⟩) else ok none

structure Encodes (a : Recovery.Frame) (m : Message) : Prop where
  root : bytes m.root.val = Entry.rootBytes a.root
  values : m.values.val = Entry.answers a.answers
  nonce : m.n.bv = Entry.nonce a

theorem read_eq (π : Slice U8) (dst : Slice F128) (len : dst.val.length = 2)
    {a : Recovery.Frame} {ws : List UInt64}
    (pass : Recovery.parse ws (proof π.val) = some a)
    {inner : epoch_joinsplit.inner.InnerProof} {v : epoch_joinsplit.composition.bridge.Responses}
    (after : WireReader) (readOK : Matches a inner v) (src : after.bytes = π)
    (off : after.pos.val = 1922) :
    read after inner v dst ⦃ z => ∃ m, z = some m ∧ Encodes a m ∧ Matches a m.inner m.responses ∧
      m.rest.bytes = π ∧ m.rest.pos.val = 1986 ⦄ := by
  have p := parsed pass
  have fit := p.fits
  unfold read
  apply WP.spec_bind (digest after (by rw [src,off]; omega))
  rintro ⟨dr,r⟩ ⟨root,rfl,rootval,buf,pos⟩
  dsimp only at buf pos
  rw [src] at buf
  rw [off] at pos
  apply WP.spec_bind (Fields.read_eq r dst (by rw [buf,pos]; omega))
  rintro ⟨yes,final,values⟩ h
  rw [ite_eq_left (by rw [len,pos,buf];omega)] at h
  obtain ⟨rfl,last,stop,hv⟩ := h
  apply (WP.spec_ok _).mpr
  dsimp only at last stop
  refine ⟨_,rfl,⟨?_,?_,?_⟩,readOK,last.trans buf,?_⟩
  · change bytes root.val = _
    rw [p.root,rootval,src,off]
  · change values.val = _
    dsimp only at hv
    rw [hv,Fields.decode,len,pos,buf,p.answers]
  · change inner.nonces.init_nonce.bv = _
    apply BitVec.eq_of_toNat_eq
    rw [Entry.nonce,BitVec.toNat_setWidth_of_le (by decide)]
    exact readOK.initial
  · change final.pos.val = _
    rw [stop,pos,len]

def run (f : Channel.Table) (c : ChainedChannel) (prior : List Security.Key) (m : Message) :
    Result (List Security.Key × Entry.Result) := do
  let result ← FieldTrial.enter f c m.root.to_slice prior
  match result with
  | none => ok ([],none)
  | some (out,p,pre) =>
    let (ch,trace) ← channel.ChainedChannel.absorb_fields (Framing.compress f) out m.values []
    let v ← FieldTrial.draw f ch m.n 5#u32 14#usize trace
    let (calls,result) := FieldTrial.verdict p v
    ok (pre ++ calls,result)

def driver (f : Channel.Table) (seed : Aeneas.Std.Array U8 32#usize)
    (b : Statement.Input) (π : Slice U8) (dst : Slice F128) := do
  let w ← public_words b
  let (start,prior) ← epoch_joinsplit.composition.recovery.begin (Framing.compress f)
    seed 26#usize w.to_slice π 21#usize []
  match start with
  | .Err _ => ok (prior,none)
  | .Ok (io,inner,v) =>
    match io.wire with
    | .Write _ => ok (prior,none)
    | .Read r =>
      let o ← read r inner v dst
      match o with
      | none => ok (prior,none)
      | some m => run f io.channel prior m

variable (f : Channel.Table) {l : DriftLab.Log Raw.O} (valid : Sampling.Consistent f l)

def agrees (d : Security.Digest) (x : Security.Public) (a : Recovery.Frame)
    (o : List Security.Key × Entry.Result) :=
  let xs := Entry.headerBytes x a.root
  let ys := Entry.answerBytes a.answers
  o = Entry.run (Entry.nonce a) f d xs ys ∧
    (Channel.log f l o.1,o.2) =
      Ironwood.Table.play f (Raw.program (Entry.game (Entry.nonce a) d xs ys)) l

include valid in
theorem run_eq {a : Recovery.Frame} {m : Message} (h : Encodes a m)
    {d : Security.Digest} {c : ChainedChannel} (x : Security.Public)
    (stored : Framing.Stored (Channel.absorb f (Channel.empty d)
      (Entry.publicBytes (Entry.words x))) c) :
    run f c (Channel.absorb f (Channel.empty d) (Entry.publicBytes (Entry.words x))).calls m ⦃
      o => agrees f (l := l) d x a o ⦄ := by
  unfold run
  apply WP.spec_bind (FieldTrial.enter_eq f c stored m.root.to_slice)
  intro o opened
  simp only [Array.val_to_slice,h.root,← Channel.append,Entry.public_eq] at opened
  obtain ⟨out,rep,rfl⟩ := opened
  apply WP.spec_bind (Framing.fields_loop f rep m.values)
  rintro ⟨ch,trace⟩ ⟨chStored,cs⟩
  dsimp only at chStored cs
  rw [h.values,Entry.fields_eq] at chStored cs
  subst trace
  apply WP.spec_bind (FieldTrial.verify f chStored
    (FieldTrial.remaining f _ _ (Entry.answer_len a.answers))
    (Entry.entrySplit (FieldStream.stream f
      (Channel.block (Channel.absorb f (Channel.empty d) (Entry.headerBytes x a.root)) 0 0) 10)).2.1 m.n)
  intro v eq
  apply (WP.spec_ok _).mpr
  unfold agrees
  dsimp only
  rw [Entry.play _ _ _ _ _ valid,← h.nonce]
  unfold Entry.run
  simp only [← eq]
  exact ⟨rfl,rfl⟩

include valid in
theorem driver_all {C : R1CS.ChipCircuit} (d : Dimensions C)
    (seed : Aeneas.Std.Array U8 32#usize) (b : Statement.Input) (π : Slice U8)
    (dst : Slice F128) (len : dst.val.length = 2) :
    driver f seed b π dst ⦃ o =>
      let x := Statement.bytes b
      Recovery.PublicPrefix (binary d x) (Entry.words x) ∧
      match Recovery.parse (Entry.words x) (proof π.val) with
      | none => o = ([],none)
      | some a => agrees f (l := l) (Channel.seed (bytes seed.val)) x a o ⦄ := by
  unfold driver
  apply WP.spec_bind (statement d b)
  intro w hw
  apply WP.spec_bind (begin_eq f seed w (Statement.bytes b) hw.2 π)
  intro z started
  have pub : Recovery.PublicPrefix (binary d (Statement.bytes b))
      (Entry.words (Statement.bytes b)) := hw.2 ▸ hw.1
  unfold Initializes at started
  cases pass : Recovery.parse (Entry.words (Statement.bytes b)) (proof π.val) with
  | none =>
    rw [pass] at started
    obtain ⟨_,rfl⟩ := started
    exact (WP.spec_ok _).mpr ⟨pub,by rw [pass]⟩
  | some a =>
    rw [pass] at started
    obtain ⟨c,r,i,v,rfl,hc,readOK,src,off⟩ := started
    apply WP.spec_bind (read_eq π dst len pass r readOK src off)
    rintro _ ⟨m,rfl,h,_⟩
    apply WP.spec_mono (run_eq f valid h (Statement.bytes b) hc)
    exact fun _ eq => ⟨pub,by rw [pass]; exact eq⟩

include valid in
theorem driver_eq {C : R1CS.ChipCircuit} (d : Dimensions C)
    (seed : Aeneas.Std.Array U8 32#usize) (b : Statement.Input) (π : Slice U8)
    (dst : Slice F128) (len : dst.val.length = 2) {a : Recovery.Frame}
    (pass : Recovery.parse (Entry.words (Statement.bytes b)) (proof π.val) = some a) :
    driver f seed b π dst ⦃ o =>
      Recovery.PublicPrefix (binary d (Statement.bytes b)) (Entry.words (Statement.bytes b)) ∧
      agrees f (l := l) (Channel.seed (bytes seed.val)) (Statement.bytes b) a o ⦄ := by
  apply WP.spec_mono (driver_all f valid d seed b π dst len)
  intro o step
  simpa only [pass] using step

/- Every first occurrence in any extension of the emitted raw log is
covered, including speculative queries in the preceding history. The
reader argument contains only the bytes and the public first-answer log. -/
include valid in
theorem bound {C : R1CS.ChipCircuit} (d : Dimensions C)
    (domain : Security.Setup → Security.Digest) (u : Security.Setup)
    (seed : Aeneas.Std.Array U8 32#usize) (seed_eq : Channel.seed (bytes seed.val) = domain u)
    (b : Statement.Input) (π : Slice U8) (dst : Slice F128) (len : dst.val.length = 2)
    {a : Recovery.Frame}
    (pass : Recovery.parse (Entry.words (Statement.bytes b)) (proof π.val) = some a) :
    driver f seed b π dst ⦃ o =>
      let x := Statement.bytes b
      Recovery.PublicPrefix (binary d x) (Entry.words x) ∧
      agrees f (l := l) (domain u) x a o ∧
      ∀ h, Channel.log f l o.1 <+: h →
        Entry.reader domain u x (proof π.val) (Raw.history h) =
          some (Entry.data f (domain u) x a) ∧
        (¬Entry.Bad (domain u) h →
          Entry.Bound f (domain u) x a.root a.answers (Entry.nonce a) h) ⦄ := by
  apply WP.spec_mono (driver_eq f valid d seed b π dst len pass)
  rintro o ⟨pub,eq⟩
  rw [seed_eq] at eq
  refine ⟨pub,eq,?_⟩
  have step := Entry.transition domain (u := u) pass valid
  dsimp only at step
  rw [Entry.public_eq,Entry.fields_eq,← eq.2] at step
  exact step.2.2

/- Both success and a failed work tag agree with the ideal trial.
The witness for the online walk is supplied by Simulator.from_program. -/
include valid in
theorem matched {C : R1CS.ChipCircuit} (d : Dimensions C)
    (domain : Security.Setup → Security.Digest) (u : Security.Setup)
    (seed : Aeneas.Std.Array U8 32#usize) (seed_eq : Channel.seed (bytes seed.val) = domain u)
    (b : Statement.Input) (π : Slice U8) (dst : Slice F128) (len : dst.val.length = 2)
    {a : Recovery.Frame}
    (pass : Recovery.parse (Entry.words (Statement.bytes b)) (proof π.val) = some a) :
    driver f seed b π dst ⦃ o =>
      let x := Statement.bytes b
      Recovery.PublicPrefix (binary d x) (Entry.words x) ∧
      agrees f (l := l) (domain u) x a o ∧
      ∀ (plan : Simulator.Schedule (domain u)) (m : DriftLab.Log Raw.O) (h : Online.Log) (c : Simulator.Codec),
        Channel.log f l o.1 <+: m → Simulator.Walk plan.rule m h c →
        m.length < 2^128 → ¬Entry.Bad (domain u) m →
        Entry.reader domain u x (proof π.val) (Raw.history m) =
          some (Entry.data f (domain u) x a) ∧
        Simulator.Matched f (domain u) x a.root a.answers (Entry.nonce a) m h o.2 ⦄ := by
  apply WP.spec_mono (bound f valid d domain u seed seed_eq b π dst len pass)
  rintro o ⟨pub,eq,read⟩
  refine ⟨pub,eq,?_⟩
  intro plan m h c cut walk fits good
  refine ⟨(read m cut).1,?_⟩
  have result := eq.1
  rw [result] at cut ⊢
  exact walk.matched f (Statement.bytes b) a.root a.answers (Entry.nonce a)
    fits good valid ((Entry.nonce_lt a).trans (by decide)) cut

end Ironwood.Verifier.Rust.EntryCodec
