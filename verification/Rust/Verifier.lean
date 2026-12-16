import Rust.Tagged
import Rust.Compare

/-! Instantiate the extracted verifier trait. Its receiver carries a
ghost history of completed trials plus the pending absorption calls. -/
noncomputable section
namespace Ironwood.Verifier.Rust.Driver
open Aeneas Aeneas.Std Result WP epoch_joinsplit.transcript epoch_joinsplit.field.gf128
open Ironwood.Boundary Ironwood.Boundary.Channel
open Ironwood.Boundary.Simulator Ironwood.Boundary.Simulator.Flow
open Ironwood.Verifier.Rust.FieldTrial
open Ironwood.Verifier.Rust.Positions (digest)
open Ironwood.Verifier.Rust.Framing (Stored compress)
open Ironwood.Security (Game Digest Key)
set_option maxRecDepth 5100
set_option maxHeartbeats 900000

structure Live where
  channel : ChainedChannel
  history : Speculation.RawLog
  pending : List Key

abbrev Status (X : Type) := core.result.Result X ChannelError
abbrev Predicate (A : Type) := core.ops.function.Fn A F128 Bool
abbrev allFields := unfiltered.closure.Insts.CoreOpsFunctionFnTupleShared0SliceF128Bool
abbrev firstOnly {A : Type} (accept : Predicate A) :=
  VerifierChannel.verify_and_sample_filtered.closure.Insts.CoreOpsFunctionFnTupleShared2SliceF128Bool
    Live accept

variable (f : Channel.Table) {A : Type}

def observe (t : Live) (xs : Slice F128) : Result Live := do
  let (c,cs) ← channel.ChainedChannel.absorb_fields (compress f) t.channel xs t.pending
  ok ⟨c,t.history,cs⟩

def finish (m : Speculation.RawLog) (r : Response) : Status Output × Live :=
  (r.1,⟨r.2.1,log f m (keys r),[]⟩)

def many (accept : Accept A) (t : Live) (n : U64) (bits : U32) (cap : U64) (k : Usize)
    (a : A) : Result (Status Output × Live) := do
  let r ← channel.ChainedChannel.verify_fields accept (compress f) (xof f)
    t.channel n bits cap k a t.pending []
  ok (finish f t.history r)

def pop (r : Status Output) (t : Live) : Result (Status F128 × Live) := do
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue v =>
    let (o,_) ← alloc.vec.Vec.pop alloc.alloc.Global v
    let x ← core.option.Option.unwrap o
    ok (.Ok x,t)
  | core.ops.control_flow.ControlFlow.Break e =>
    let err ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
      F128 (core.convert.FromSame ChannelError) e
    ok (err,t)

def methods : VerifierChannel Live where
  observe_slice := observe f
  observe t x := do
    let v ← core.slice.raw.from_ref x
    observe f t v
  verify_and_sample_filtered_vec := many f
  verify_and_sample t n bits := do
    let a ← unfiltered
    let (r,after) ← many f allFields t n bits core.num.U64.MAX 1#usize a
    pop r after
  verify_and_sample_filtered accept t n bits a := do
    let (r,after) ← many f (firstOnly accept) t n bits core.num.U64.MAX 1#usize a
    pop r after
  verify_and_sample_vec t n bits k := do
    let a ← unfiltered
    many f allFields t n bits core.num.U64.MAX k a

theorem defaults :
    (methods f).observe = VerifierChannel.observe.default (methods f) ∧
    (methods f).verify_and_sample = VerifierChannel.verify_and_sample.default (methods f) ∧
    (∀ {A : Type} (p : Predicate A), (methods f).verify_and_sample_filtered p =
      VerifierChannel.verify_and_sample_filtered.default (methods f) p) ∧
    (methods f).verify_and_sample_vec = VerifierChannel.verify_and_sample_vec.default (methods f) :=
  ⟨rfl,rfl,fun _ => rfl,rfl⟩

theorem scalar {v : Output} {x : F128} (h : v.val = [x]) (t : Live) :
    pop (.Ok v) t = ok (.Ok x,t) := by
  simp [pop,core.result.Result.Insts.CoreOpsTry.branch,alloc.vec.Vec.pop,h,core.option.Option.unwrap]

theorem error (e : ChannelError) (t : Live) : pop (.Err e) t = ok (.Err e,t) := by
  simp [pop,core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]

def cv (t : Live) := digest t.channel.cv

def Valid (t : Live) :=
  Stored (empty (cv t)) t.channel ∧ t.pending = [] ∧ Sampling.Consistent f t.history

theorem lift (s : Stage) (accept : Accept A) (a : A) {t : Live} (clean : t.pending = [])
    (xs : Slice F128) (n : U64) :
    (Std.bind (observe f t xs) (fun u =>
      many f accept u n (InnerDraw.width s) InnerDraw.limit (InnerDraw.fields s) a)) =
    (Std.bind (InnerDraw.send f s accept a t.channel xs n)
      (fun r => ok (finish f t.history r))) := by
  unfold InnerDraw.send observe many
  rw [clean]
  erw [Std.bind_assoc,Std.bind_assoc]
  congr 1
  funext p
  rcases p with ⟨c,cs⟩
  simp

def play (g : Game Bool) (t : Live) := Ironwood.Table.play f (Raw.program g) t.history

def Arrived (s : Stage) (allow : List F128 → Bool) (next : Digest → List F128 → Game Bool)
    (expected : Speculation.RawLog × Bool) (r : Status Output × Live) : Prop :=
  match r.1 with
  | .Ok v => Valid f r.2 ∧ v.val.length = s.count ∧ allow v.val ∧
      play f (next (cv r.2) v.val) r.2 = expected
  | .Err _ => (r.2.history,false) = expected

theorem arrive (s : Stage) (accept : Accept A) (a : A)
    (allow : List F128 → Bool) (next : Digest → List F128 → Game Bool)
    (filter_eq : ∀ v : Output, v.val.length = s.count →
      accept.call a (alloc.vec.Vec.deref v) = ok (allow v.val))
    {t : Live} (valid : Valid f t) (xs : Slice F128)
    (room : (absorb f (empty (cv t)) (Entry.fields xs.val)).pending.length ≤ 56)
    {n : U64} {i : UInt16} (eq : n.val = i.toNat) :
    let g := Tagged.game s (cv t) (Entry.fields xs.val) i (InnerDraw.checked s allow next)
    (Std.bind (observe f t xs) (fun u =>
      many f accept u n (InnerDraw.width s) InnerDraw.limit (InnerDraw.fields s) a))
       ⦃ r => Arrived f s allow next (play f g t) r ⦄ := by
  intro g
  erw [lift f s accept a valid.2.1 xs n]
  apply WP.spec_bind (InnerDraw.game f s accept a allow next filter_eq valid.1 xs room eq valid.2.2)
  rintro ⟨o,ch,cs,rs⟩ ⟨ready,good,same⟩
  apply (WP.spec_ok _).mpr
  cases o with
  | Ok v => exact ⟨⟨ready.1,rfl,good⟩,ready.2.1,ready.2.2,same⟩
  | Err e => exact same


end Ironwood.Verifier.Rust.Driver
