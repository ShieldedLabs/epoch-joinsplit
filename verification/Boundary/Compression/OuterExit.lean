import Boundary.Compression.OuterPipe

/-! Reverse the public fold transitions and recover both authenticated
links and terminal disclosure. The decoder needs none of the reserved
positions or weight order. -/
noncomputable section
namespace Ironwood.Boundary.Simulator.Flow.Pipe
open Drift Folding Security Speculation Ironwood.Inner Outer Binary
open scoped Classical
set_option maxHeartbeats 1200000
set_option maxRecDepth 6900
set_option synthInstance.maxSize 7200

theorem stage {s : Shape} {I : Type} [Fintype I]
    (v : Binary.View GF128 I s.m s.depth) (bad : Pins GF128 s → Prop)
    (l : Drift.Log (Outer.Answer GF128 s Routes.Closed))
    (claim : Binary.Sum GF128 s.m s.depth) (p : Pins GF128 s) (y : Fin s.anchors → GF128)
    (ms : Wire.Rounds GF128 s s.depth) (x : State GF128 s 0)
    (entry : l.lookup .entry = some p)
    (played : (Online.foldVerifier Routes.Closed s s.depth
      (Folding.start claim p y) ms).replay l = some x) :
    ((reduceStage Routes.Closed v bad).reduce claim (y,ms)).replay l = some x := by
  rw [reduceStage,Reduction.compose,Online.public_rounds]
  dsimp only
  erw [Algo.replay_bind]
  have hand : ((enter Routes.Closed v bad).reduce claim y).replay l =
      some (Folding.start claim p y) := by
    change (l.lookup .entry).bind (fun u => some (Folding.start claim u y)) = _
    rw [entry]; rfl
  erw [hand]
  exact played

variable (u : Online.Setup) (a b : Online.Stamp) (x : A) (y : B)
    {g : Context} {cv : Digest} {w : WireIn} {m : RawLog} {out : X}

attribute [local irreducible] Linkage.game Last.game Lane.game

def Right (l : Online.Log) (c : Online.Stamp) (msg : Online.LinkMessage Third.shape)
    (o : Online.Disclosure Second.schedule) (z : C) :=
  Online.Linked (right u) Commitment.LaneCodec.second b (Online.raw l)
    (Outer.Family.slice l (.third a b c)) y msg o z

def Left (l : Online.Log) (msg : Online.LinkMessage Second.shape)
    (o : Online.Disclosure First.schedule) (z : B) :=
  Online.Linked (left u) Commitment.LaneCodec.first a (Online.raw l)
    (Outer.Family.slice l (.second a b)) x msg o z

theorem fromB (valid : y.ok) (lin : Wire.linear y) (size : y.count = Second.shape.fresh 0)
    (pos : Live g cv (visitB u a b y)) (ok : Sampling.Consistent g.table m)
    (run : Drift.Table.play g.table (Raw.program (second u a.root b.root x cv w y)) m =
      (g.raw,some out)) :
    ∃ (c : Online.Stamp) (z : C) (msg : Online.LinkMessage Third.shape)
      (o : Online.Disclosure Second.schedule) (last : Terminal.Message GF128)
      (tree : Commitment.Opening GF128 Third.schedule) (v : WireIn),
      Right u a b y g.ideal c msg o z ∧ Online.ClosedOut g.ideal a b c z last tree ∧
      ∀ h, Terminal.reconstruct z last.1 = some h →
        out = exit a.root b.root c.root x y z v h := by
  unfold second at run
  erw [Linkage.game_eq _ _ _ _ (Linkage.third a b)] at run
  have small : Linkage.price Second.schedule y.count < 2^64 := by rw [size]; decide
  unfold visitB at pos
  obtain ⟨c,msg,o,z,d,v,l,link,good,_,_,active,stable,play⟩ :=
    Linkage.replay Commitment.LaneCodec.second b.root (right u) (Linkage.third a b)
      y (by decide) small valid lin pos ok run
  unfold final at play
  obtain ⟨last,tree,j,close,done⟩ :=
    Last.replay (Format.vector 96) a b c z (exit a.root b.root c.root x y z) good active stable play
  exact ⟨c,z,msg,o,last,tree,j,link,close,done⟩

theorem fromA (valid : x.ok) (lin : Wire.linear x) (size : x.count = First.shape.fresh 0)
    (pos : Live g cv (visitA u a x)) (ok : Sampling.Consistent g.table m)
    (run : Drift.Table.play g.table (Raw.program (first u a.root cv w x)) m =
      (g.raw,some out)) :
    ∃ (b : Online.Stamp) (y : B) (msg : Online.LinkMessage Second.shape)
      (o : Online.Disclosure First.schedule) (d : Digest) (v : WireIn) (l : RawLog),
      Left u a b x g.ideal msg o y ∧ y.ok ∧ Wire.linear y ∧ y.count = Second.shape.fresh 0 ∧
      Live g d (visitB u a b y) ∧ Sampling.Consistent g.table l ∧
      Drift.Table.play g.table (Raw.program (second u a.root b.root x d v y)) l = (g.raw,some out) := by
  unfold first at run
  erw [Linkage.game_eq _ _ _ _ (Linkage.second a)] at run
  have small : Linkage.price First.schedule x.count < 2^64 := by rw [size]; decide
  unfold visitA at pos
  obtain ⟨b,msg,o,y,d,v,l,link,good,linear,count,active,stable,play⟩ :=
    Linkage.replay Commitment.LaneCodec.first a.root (left u) (Linkage.second a)
      x (by decide) small valid lin pos ok run
  exact ⟨b,y,msg,o,d,v,l,link,good,linear,count,active,stable,play⟩

end Ironwood.Boundary.Simulator.Flow.Pipe
