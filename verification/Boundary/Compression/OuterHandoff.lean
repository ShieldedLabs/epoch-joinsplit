import Boundary.Compression.OuterReserve
import Boundary.Compression.OuterCost

/-! One complete link, from a folded predecessor to a folded successor.
The raw schedule is independent of log routing and of the private
permutation reserved for each query set. -/
noncomputable section
namespace Ironwood.Boundary.Simulator.Flow
open Drift Folding Security FieldStream Speculation Ironwood.Inner Outer PositionSwap Binary
open Verifier.Recovery (familyStamp)
open scoped Classical
set_option maxHeartbeats 1250000
set_option maxRecDepth 6500
set_option synthInstance.maxSize 6500

theorem Lane.game_eq {s : Shape} {D X : Type} {O : D → Type}
    (r t : Lane s O) (go : Lane.Then s 0 X) (n : ℕ) :
    r.game go n = t.game go n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Lane.game,Lane.game,ih]
    rfl

namespace Linkage
variable {s : Outer.Schedule} {b : Shape} {K X : Type}
    (fmt : Commitment.Layout (Cube s.shape.depth GF128)) (old : Digest)
    (L : Link GF128 s.Position K s.shape b s.queries)
    (r : Linkage s b) (x : State GF128 s.shape 0)

abbrev After (b : Shape) (X : Type) := Digest → Lane.Then b 0 X

def game (next : After b X) (cv : Digest) (w : WireIn) : Game (Option X) :=
  Successor.game b cv w fun root d v p =>
    reserve fmt old L r x p ((r.lane (familyStamp cv root)).game (next root) b.depth) d v

def visit (go : Online.Stamp → State GF128 b 0 → Flow) :=
  r.ask fun a p =>
    selector L r a x p fun y => (r.lane a).sequence (go a) b.depth le_rfl y

def cost {s : Outer.Schedule} (fmt : Commitment.Layout (Cube s.shape.depth GF128))
    (b : Shape) (n : ℕ) :=
  Split.plainMore (b.anchors*(b.depth+b.m))+1+
    ((Format.vector b.anchors).blocks+(10+(allowance (s := s) fmt n+Lane.invoice b b.depth)))

theorem within (cv : Digest) (w : WireIn) {next : After b X} {q : ℕ}
    (depth : 0 < b.depth)
    (cap : ∀ root d v y, y.count = b.fresh 0 → (next root d v y).within q) :
    (game fmt old L r x next cv w).within (cost (s := s) fmt b x.count+q) := by
  rw [cost,Nat.add_assoc,Nat.add_assoc (Format.vector b.anchors).blocks,
    Nat.add_assoc 10,Nat.add_assoc (allowance (s := s) fmt x.count)]
  apply Successor.within
  intro root d v p
  apply reserve_cap
  intro c u y
  apply Lane.within
  intro e t z count
  rw [ite_eq_right (Nat.ne_of_gt depth)] at count
  exact cap _ _ _ _ count

variable {g : Context} {cv : Digest} {w : WireIn} {m : RawLog} {out : X}
    {go : Online.Stamp → State GF128 b 0 → Flow} {next : After b X}
    [Fintype K]

theorem replay (depth : 0 < b.depth) (small : price s x.count < 2^64)
    (good : x.ok) (lin : Wire.linear x)
    (pos : Live g cv (visit L r x go)) (ok : Sampling.Consistent g.table m)
    (play : Drift.Table.play g.table (Raw.program (game fmt old L r x next cv w)) m = (g.raw,some out)) :
    ∃ (a : Online.Stamp) (message : Online.LinkMessage b) (o : Online.Disclosure s)
      (y : State GF128 b 0) (d : Digest) (v : WireIn) (l : RawLog),
      Online.Linked L fmt (familyStamp cv old) (Online.raw g.ideal) ((r.lane a).localLog g.ideal) x message o y ∧
      y.ok ∧ Wire.linear y ∧ y.count = b.fresh 0 ∧
      Live g d (go a y) ∧ Sampling.Consistent g.table l ∧
      Drift.Table.play g.table (Raw.program (next a.root d v y)) l = (g.raw,some out) := by
  unfold visit at pos
  unfold game at play
  obtain ⟨a,p,c,u,k,entry,live,stable,run⟩ := r.toSuccessor.replay pos ok play
  obtain ⟨t,e,j,h,verified,linear,valid,after,prior,more⟩ :=
    reserved fmt old L r a x p small entry live stable run
  rw [Lane.game_eq _ (r.lane a)] at more
  obtain ⟨rounds,y,d,v,l,folded,gated,stays,count,active,consistent,done⟩ :=
    (r.lane a).replay after prior more
  rw [ite_eq_right (Nat.ne_of_gt depth)] at count
  refine ⟨a,((t.answers,t.sample,t.weights,()),rounds),t.opening,y,d,v,l,?_,
    gated valid,stays linear,count,active,consistent,done⟩
  obtain ⟨ctx,z,mix,pin,sample,oldEq,tag,auth,hit,pass,eq⟩ := verified
  refine ⟨ctx,z,mix,pin,sample,by rw [oldEq]; exact good,by rw [oldEq]; exact lin,
    tag,auth,hit,pass,?_⟩
  rw [eq] at folded
  exact folded

end Linkage
end Ironwood.Boundary.Simulator.Flow
