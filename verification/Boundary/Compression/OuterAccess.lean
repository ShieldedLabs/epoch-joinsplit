import Boundary.Compression.OuterQuery
import Boundary.Compression.OuterEntry

/-! The successor anchor log, the predecessor sample and the link
weights all belong to the same routed log. Record the raw family
on each sample or weight trial, without changing the wire nonce. -/
noncomputable section
namespace Ironwood.Boundary.Simulator.Flow
open Drift Folding Security FieldStream Speculation Ironwood.Inner Outer
open scoped Classical
set_option maxHeartbeats 580000
set_option maxRecDepth 4700
set_option synthInstance.maxSize 5600

def attempt (b : Block) : Link.Attempt := Fin.ofNat _ (label b).2.toNat

def trialId (b : Block) : Link.Trial := (attempt b,label b)

theorem attempt_eq (state : Channel.State) {bits : ℕ} (pos : 0 < bits) (i : Link.Attempt) :
    attempt (Channel.block state bits (BitVec.ofNat 64 i.val)) = i := by
  have lt : i.val < 2^32 := i.isLt
  rw [attempt,label_nonce _ pos]
  apply Fin.ext
  change (i.val % 2^64) % 2^32 = i.val
  rw [Nat.mod_eq_of_lt (show i.val < 2^64 by omega),Nat.mod_eq_of_lt lt]

abbrev Related (s : Outer.Schedule) (b : Shape) :=
  Link.Result (F := GF128) (I := s.Position) (a := s.shape) (b := b) (j := s.queries) Routes.Closed

structure Linkage (s : Outer.Schedule) (b : Shape) extends Successor b (Related s b) where
  width : s.logN ≤ 64
  fits : s.queries ≤ 2^s.logN
  points : ∀ a u k, nameOf ((lane a).query (.outside (.positions u (trialId k)))) = direct (label k)
  weights : ∀ a z k, nameOf ((lane a).query (.outside (.weights z (trialId k)))) = direct (label k)

namespace Linkage

def second (a : Online.Stamp) : Linkage First.schedule Second.shape :=
  ⟨Successor.second a,by decide,by decide,fun _ _ _ => rfl,fun _ _ _ => rfl⟩

def third (a c : Online.Stamp) : Linkage Second.schedule Third.shape :=
  ⟨Successor.third a c,by decide,by decide,fun _ _ _ => rfl,fun _ _ _ => rfl⟩

variable {s : Outer.Schedule} {b : Shape} (r : Linkage s b) (a : Online.Stamp)
    (x : State GF128 s.shape 0) (p : Pins GF128 b)

abbrev Opened (s : Outer.Schedule) (b : Shape) :=
  Link.Opened GF128 s.Position s.shape b s.queries

def question (y : Fin b.anchors → GF128) (k : Block) : Outer.Key GF128 b
    (Link.Query GF128 s.Position Empty s.shape b s.queries) :=
  .outside (.positions (x,⟨p,y⟩) (trialId k))

def place (y : Fin b.anchors → GF128) : Positions s.logN s.queries where
  input k := (r.lane a).query (question x p y k)
  named k := r.points a (x,⟨p,y⟩) k
  iso k := (r.lane a).answer (question x p y k)
  width := r.width

def samples (after : Opened s b → Flow) :=
  let _ : Nonempty (Fin s.queries ↪ PositionSwap.Candidate s.logN) := ⟨Fin.castLEEmb r.fits⟩
  Query.selector (Format.vector b.anchors) r.width (r.place a x p)
    (fun y k v => after ⟨(x,⟨p,y⟩),attempt k,v⟩)

abbrev Continue (s : Outer.Schedule) (X : Type) :=
  Digest → Finset s.Position → Game (Option X)

theorem sampled {X : Type} {go : Continue s X} {after : Opened s b → Flow}
    {g : Context} {cv : Digest} {z : X} {m : RawLog}
    {y : Fin b.anchors → GF128} {i : Option Link.Attempt}
    (live : Live g cv (r.samples a x p after))
    (ok : Sampling.Consistent g.table m)
    (play : Drift.Table.play g.table (Raw.program
      (Query.game (Format.vector b.anchors) r.width go s.queries cv y i)) m = (g.raw,some z)) :
    ∃ (id : Link.Trial) (v : Link.Reservation s.Position s.queries) (d : Digest) (l : RawLog),
      i = some id.1 ∧
      ((r.lane a).localLog g.ideal).lookup (.outside (.positions (x,⟨p,y⟩) id)) = some v ∧
      (Link.reveal v).1 = 0 ∧ Live g d (after ⟨(x,⟨p,y⟩),id.1,Link.reveal v⟩) ∧
      Sampling.Consistent g.table l ∧
      Drift.Table.play g.table (Raw.program (go d (Finset.univ.map (Link.reveal v).2))) l =
        (g.raw,some z) := by
  let _ : Nonempty (Fin s.queries ↪ PositionSwap.Candidate s.logN) := ⟨Fin.castLEEmb r.fits⟩
  obtain ⟨n,eq,u,l,look,tag,active,stable,done⟩ := Query.replay (Format.vector b.anchors)
    r.width go (r.place a x p) (fun y k v => after ⟨(x,⟨p,y⟩),attempt k,v⟩) live ok play
  let k := (Format.vector b.anchors).block g.table cv y (BitVec.ofNat 64 n.val)
  have same : attempt k = n := attempt_eq _ (by decide : 0 < 18) n
  refine ⟨trialId k,(r.place a x p y).iso k u,_,l,eq.trans (congrArg some same.symm),
    ?_,tag,active,stable,done⟩
  change ((r.lane a).localLog g.ideal).lookup (question x p y k) = _
  rw [(r.lane a).lookup]
  exact (congrArg (Option.map ((r.lane a).answer (question x p y k))) look)

end Linkage
end Ironwood.Boundary.Simulator.Flow
