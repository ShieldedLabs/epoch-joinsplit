import Rust.FoldLoop

/-! Correspondence for the production RS reduction. The history of
deferred probes is retained for the terminal equation. -/
noncomputable section
namespace Ironwood.Verifier.Rust.Fold
variable {origin : ByteArray}
open Aeneas Aeneas.Std Result
open epoch_joinsplit epoch_joinsplit.field.gf128 outer.claim
open Ironwood.Boundary Simulator Simulator.Flow
open EntryCodec (Live)
open Drift Folding
open Draw (bind_eq_ok post)
set_option maxHeartbeats 1400000
set_option maxRecDepth 7300

structure Limits (s : Shape) : Prop where
  positive : 0 < s.workBits
  small : s.workBits + 7 < 64
  dimension : s.m + s.depth ≤ Usize.max
  batch : ∀ i : Fin s.depth, s.fresh i ≤ 5

theorem firstLimits : Limits Outer.First.schedule.shape :=
  ⟨by decide,by decide,by change 20 ≤ Usize.max; scalar_tac,by decide⟩
theorem secondLimits : Limits Outer.Second.schedule.shape :=
  ⟨by decide,by decide,by change 16 ≤ Usize.max; scalar_tac,by decide⟩
theorem thirdLimits : Limits Outer.Third.schedule.shape :=
  ⟨by decide,by decide,by change 12 ≤ Usize.max; scalar_tac,by decide⟩

variable {shape : Shape}

def Ready (offset : F128) (d : Deferred) (a : Buffer) : (j : ℕ) → State F128 shape j → Prop
  | 0,x => d.target = x.ordinary.target + correction offset d ∧ Exit a x
  | _+1,x => d.target = x.ready.target + correction offset d ∧ All a.slice x.anchors

/-- Record the linear fold and the ordered probes added at each step.
No typed log or coupling between independent oracles is required. -/
def Chain (offset : F128) (out : Deferred) (last : State F128 shape 0) :
    (j : ℕ) → State F128 shape j → Deferred → Prop
  | 0,x,d => x = last ∧ d = out
  | n+1,x,d => ∃ (y : State F128 shape n) (b : Deferred) (a : Buffer) (z : F128),
      z ≠ 1 ∧ y.path = x.path.push z ∧ y.count = shape.fresh n ∧
      y.ordinary.linear = Binary.fold z x.ready.linear ∧
      (Outer.Wire.linear x → Outer.Wire.linear y) ∧
      b.folds.val = d.folds.val ++ [z] ∧ b.links = d.links ∧ Updated offset d b a n y ∧
      Chain offset out last n y b

variable {offset : F128}

private theorem progress {n : ℕ} {y : State F128 shape n} {d b : Deferred} {a : Buffer}
    (h : Updated offset d b a n y) (few : y.count ≤ 5) :
    Ready offset b a n y ∧ b.probes.val.length ≤ d.probes.val.length + 5 := by
  cases n with
  | zero =>
    obtain ⟨eq,keep,exit⟩ := h
    exact ⟨⟨eq,exit⟩,by rw [keep]; omega⟩
  | succ n =>
    obtain ⟨eq,all,v,packed,added⟩ := h
    refine ⟨⟨eq,all⟩,?_⟩
    rw [added,List.length_append,List.length_zip]
    have len : v.val.length = y.count := packed.1
    omega

variable {code : outer.encoder.Encoder} {s : Outer.Schedule} {k : ℕ}
    {fmt : Commitment.Layout (Binary.Cube s.shape.depth Inner.GF128)}
    (p : Stage.Descriptor code s k fmt) (lim : Limits s.shape)
    {f : Channel.Table} {dim i : Usize} {d out : Deferred} {r reader : codec.WireReader}
    {c after : Live} {a next : Buffer} {cv : Security.Digest} {w : WireIn}

def Finished (origin : ByteArray) (offset : F128) (f : Channel.Table) (d : Deferred) (cv : Security.Digest) (w : WireIn) (c : Live)
    (out : Deferred) (reader : codec.WireReader) (after : Live) (next : Buffer)
    (priorFolds : List F128) (n : ℕ) (x : State F128 shape n) :=
  ∃ (y : State F128 shape 0) (b : Security.Digest) (u : WireIn),
    out.target = y.ordinary.target + correction offset out ∧ Exit next y ∧
    out.folds.val = priorFolds ++ Verifier.Leaf.draws y.path ∧ out.links = d.links ∧
    out.probes.val.length ≤ d.probes.val.length + 5*n ∧ Chain offset out y n x d ∧
    Wire.Aligned origin reader u ∧ Framing.Stored (Channel.empty b) after.channel ∧
    ∀ {D X : Type} {O : D → Type} (lane : Lane shape O) (go : Lane.Then shape 0 X)
        l, Sampling.Consistent f l →
      Drift.Table.play f (Raw.program (lane.game go n cv w x)) (Channel.log f l c.oracle) =
      Drift.Table.play f (Raw.program (go b u y)) (Channel.log f l after.oracle)

include p lim in
private theorem sequence (size : dim.val = s.shape.m + s.shape.depth)
    (priorFolds : List F128) (n : ℕ) (x : State F128 s.shape n)
    (left : i.val + n = s.shape.depth)
    (ready : Ready offset d a n x) (path : d.folds.val = priorFolds ++ Verifier.Leaf.draws x.path)
    (room : d.folds.val.length + n ≤ Usize.max)
    (fit : d.probes.val.length + 5*n ≤ Usize.max)
    (aligned : Wire.Aligned origin r w) (start : Framing.Stored (Channel.empty cv) c.channel)
    (run : runLoop f code.shape dim d r c a i = ok (.Ok (),out,reader,after,next)) :
    Finished origin offset f d cv w c out reader after next priorFolds n x := by
  induction n generalizing i d a c r cv w with
  | zero =>
    rw [stop (by rw [p.depth]; omega)] at run
    cases Result.ok_injective run
    obtain ⟨eq,exit⟩ := ready
    exact ⟨x,cv,w,eq,exit,path,rfl,le_rfl,⟨rfl,rfl⟩,aligned,start,fun _ _ _ _ => rfl⟩
  | succ n ih =>
    obtain ⟨cfg,b,u,t,v,j,param,inc,step,tail⟩ := iteration p left size run
    obtain ⟨eq,all⟩ := ready
    have few : s.shape.fresh n ≤ 5 := lim.batch ⟨n,by omega⟩
    obtain ⟨y,h,m,z,ne,shift,count,linear,stays,folds,links,updated,move,stored,play⟩ :=
      round aligned f start param lim.small lim.positive x eq all (by omega) (by omega) step
    obtain ⟨nextReady,added⟩ := progress updated (count.trans_le few)
    have seen : b.folds.val = priorFolds ++ Verifier.Leaf.draws y.path := by
      rw [folds,path,shift,Verifier.Leaf.draws,List.append_assoc]
    have space : b.folds.val.length + n ≤ Usize.max := by
      rw [folds,List.length_append,List.length_singleton]; omega
    obtain ⟨last,digest,endAt,target,exit,final,same,le,chain,done,empty,finish⟩ :=
      ih y (by omega) nextReady seen space (by omega) move stored tail
    refine ⟨last,digest,endAt,target,exit,final,same.trans links,by omega,
      ⟨y,b,v,z,ne,shift,count,linear,stays,folds,links,updated,chain⟩,done,empty,?_⟩
    intro D X O lane go l ok
    exact (play lane (lane.game go n) l ok).trans (finish lane go l ok)

include p lim in
theorem reduce (x : State F128 s.shape s.shape.depth)
    (ready : Ready offset d a s.shape.depth x)
    (room : d.folds.val.length + s.shape.depth ≤ Usize.max)
    (fit : d.probes.val.length + 5*s.shape.depth ≤ Usize.max)
    (aligned : Wire.Aligned origin r w) (start : Framing.Stored (Channel.empty cv) c.channel)
    (path : x.path = .start)
    (run : outer.protocol.Deferred.reduce (Framing.keyOracle f) d r c code.shape a =
      ok (.Ok (),out,reader,after,next)) :
    Finished origin offset f d cv w c out reader after next d.folds.val s.shape.depth x := by
  unfold outer.protocol.Deferred.reduce at run
  obtain ⟨empty,_,run⟩ := bind_eq_ok run
  split at run
  · cases Result.ok_injective run
  obtain ⟨m,get,run⟩ := bind_eq_ok run
  have size := post get (First.dimension _ _ p.dimension (by rw [p.depth]; exact lim.dimension))
  rw [p.depth] at size
  exact sequence p lim size d.folds.val _ x (by simp) ready
    (by rw [path,Verifier.Leaf.draws,List.append_nil]) room fit aligned start run

end Ironwood.Verifier.Rust.Fold
