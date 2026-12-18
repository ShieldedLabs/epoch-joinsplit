import Boundary.Compression.OuterDisclosure
import Boundary.Compression.OuterSorted

/-! Pin the successor before asking for the old positions. The raw
game sees the sorted set alone. The replay selects the permutation
of the same set already reserved in the ideal sample. -/
noncomputable section
namespace Ironwood.Boundary.Simulator.Flow
open Drift Folding Security FieldStream Speculation Ironwood.Inner Outer PositionSwap Binary
open scoped Classical
set_option maxHeartbeats 1100000
set_option maxRecDepth 6800
set_option synthInstance.maxSize 6500

namespace Linkage
variable {s : Outer.Schedule} {b : Shape} {K X : Type}
    (fmt : Commitment.Layout (Cube s.shape.depth GF128)) (root : Digest)
    (L : Link GF128 s.Position K s.shape b s.queries)
    (r : Linkage s b) (a : Online.Stamp)
    (x : State GF128 s.shape 0) (p : Pins GF128 b)

abbrev Stage (b : Shape) (X : Type) := Digest → WireIn → State GF128 b b.depth → Game (Option X)

def reserve (next : Stage b X) (cv : Digest) (w : WireIn) : Game (Option X) :=
  match w.take b.anchors with
  | none => .done none
  | some (y,v) =>
    let trial := v.nonce (2^32)
    let u := (trial.map Prod.snd).getD v
    Query.game (Format.vector b.anchors) r.width
      (fun d => ordered s.queries (disclose fmt root L x
        (fun t c claim => next c t (Folding.start claim p y)) d u))
      s.queries cv y (trial.map Prod.fst)

def selector (go : State GF128 b b.depth → Flow) :=
  r.samples a x p fun z =>
    combine L r a z fun claim => go (Folding.start claim z.prior.2.points z.prior.2.values)

theorem reserve_cap (cv : Digest) (w : WireIn) {next : Stage b X} {q : ℕ}
    (cap : ∀ d v y, (next d v y).within q) :
    (reserve fmt root L r x p next cv w).within
      ((Format.vector b.anchors).blocks+(10+(allowance (s := s) fmt x.count+q))) := by
  dsimp only [reserve]
  split
  · trivial
  refine Query.within _ _ _ _ _ _ ?_
  intro d pos
  refine ordered_cap ?_ pos
  intro e
  exact disclose_cap _ _ _ _ _ _ _ (fun _ _ _ => cap _ _ _)

variable {g : Context} {cv : Digest} {w : WireIn} {m : RawLog} {out : X}
    {go : State GF128 b b.depth → Flow} {next : Stage b X}

structure Chosen (s : Outer.Schedule) (b : Shape) where
  answers : Fin b.anchors → GF128
  sample : Link.Trial
  weights : Link.Trial
  opening : Online.Disclosure s
  start : State GF128 b b.depth

variable [Fintype K]

def Checked (g : Context) (q : Chosen s b) : Prop :=
  ∃ (u : Link.Context GF128 s.shape b) (z : Opened s b) (c : Link.Mix z),
    let l := (r.lane a).localLog g.ideal
    ((L.pinNext Routes.Closed).reduce x q.answers).replay l = some u ∧
    ((L.sample Routes.Closed).reduce u q.sample).replay l = some z ∧
    z.prior.1 = x ∧ z.sample.1 = 0 ∧
    (q.opening.opening.check fmt root z.prior.1.path z.sample.2 q.opening.values).replay
      (Online.raw g.ideal) = some True ∧
    l.lookup (.outside (.weights z q.weights)) = some c ∧ c.1 = 0 ∧
    q.start = Folding.start ((L.batchWith z q.opening.values).mix c.2).claim
      z.prior.2.points z.prior.2.values

theorem reserved (small : price s x.count < 2^64)
    (entry : ((r.lane a).localLog g.ideal).lookup .entry = some p)
    (live : Live g cv (selector L r a x p go)) (ok : Sampling.Consistent g.table m)
    (run : Drift.Table.play g.table (Raw.program (reserve fmt root L r x p next cv w)) m =
      (g.raw,some out)) :
    ∃ (q : Chosen s b) (d : Digest) (t : WireIn) (l : RawLog),
      Checked fmt root L r a x g q ∧ Wire.linear q.start ∧ q.start.ok ∧
      Live g d (go q.start) ∧ Sampling.Consistent g.table l ∧
      Drift.Table.play g.table (Raw.program (next d t q.start)) l = (g.raw,some out) := by
  dsimp only [reserve] at run
  split at run
  · cases (show (none : Option X) = some out from congrArg Prod.snd run)
  rename_i y v _
  unfold selector at live
  obtain ⟨trial,drawn,d,u,_,lookup,tag,after,stable,play⟩ := r.sampled a x p live ok run
  erw [ordered_eq _ (Link.reveal drawn).2] at play
  let z : Opened s b := ⟨(x,⟨p,y⟩),trial.1,Link.reveal drawn⟩
  obtain ⟨o,i,c,f,t,l,auth,coins,zero,last,good,done⟩ :=
    disclosed fmt root L r a z small after stable play
  let claim := ((L.batchWith z o.values).mix c.2).claim
  let q : Chosen s b := ⟨y,trial,i,o,Folding.start claim p y⟩
  refine ⟨q,f,t,l,?_,rfl,trivial,last,good,done⟩
  refine ⟨(x,⟨p,y⟩),z,c,?_,?_,rfl,tag,auth,coins,zero,rfl⟩
  · simp only [q,Link.pinNext,EntryPoint.pin,Algo.replay,entry,Option.bind_some]
    rfl
  · simp only [q,Link.sample,Algo.replay,lookup,Option.bind_some]
    rfl

end Linkage
end Ironwood.Boundary.Simulator.Flow
