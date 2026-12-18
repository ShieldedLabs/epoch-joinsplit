import Boundary.Compression.OuterSample
import Boundary.Compression.OuterArrive
import Boundary.Compression.RawChain

/-! Position sampling after the new anchors, or the terminal tail.
Only the prefix of the family consumed by the sampler enters the log.
The continuation sees the actual set of distinct positions. -/
noncomputable section
namespace Ironwood.Boundary.Simulator.Flow
open Drift Security FieldStream Speculation PositionSwap Verifier.Query Outer.Link Ironwood.Inner
open scoped Classical
set_option maxHeartbeats 970000
set_option maxRecDepth 5600
set_option synthInstance.maxSize 6000

def Format.vector (k : ℕ) : Format (Fin k → GF128) 18 :=
  have h : k/4*4+k%4 = k := by omega
  ⟨k/4,k%4,by simp only [Frame.Fits,ite_eq_left (by decide : 18 > 0)]; omega,
    fun x i => x (i.cast h),fun u i => u (i.cast h.symm),fun _ => rfl⟩

theorem Format.vector_bytes {k : ℕ} (x : Fin k → GF128) :
    (Format.vector k).bytes x = Entry.fields (List.ofFn x) := by
  rw [Format.bytes,List.ofFn_congr (show (Format.vector k).blocks*4+(Format.vector k).tail = k by
    simp only [Format.vector]; omega)]
  rfl

namespace Query
variable {bits k : ℕ} {A X : Type} (a : Format A 18) (h : bits ≤ 64)
    (next : Digest → Finset (Candidate bits) → Game (Option X))

def proceed : Option (Digest × Finset (Candidate bits)) → Game (Option X)
  | none => .done none
  | some (d,s) => next d s

def game (k : ℕ) (cv : Digest) (x : A) (i : Option Attempt) : Game (Option X) :=
  Channel.receive (fun t => match i with
    | none => .done none
    | some n => Front.chain (proceed next) (Channel.positionGame h k (BitVec.ofNat 64 n.val) t))
    (Channel.empty cv) (a.bytes x)

theorem within {q : ℕ} (cv : Digest) (x : A) (i : Option Attempt)
    (cap : ∀ d p, (next d p).within q) :
    (game a h next k cv x i).within (a.blocks+(10+q)) := by
  refine Channel.receive_within ?_ _ _ (by simp [Channel.empty]) ?_
  · intro t
    cases i with
    | none => trivial
    | some n =>
      apply Front.chain_cost (Channel.position_within _ _ _ _)
      rintro (_ | ⟨d,p⟩)
      · trivial
      · exact cap _ _
  · simp only [Channel.empty,List.length_nil,Nat.zero_add,Format.bytes,fields_len,List.length_ofFn]
    have small := a.fit
    rw [Frame.Fits,ite_eq_left (by decide : 18 > 0)] at small
    omega

variable {m : RawLog} {g : Context} {cv : Digest} {x : A} {i : Option Attempt} {z : X}

theorem run (ok : Sampling.Consistent g.table m)
    (play : Drift.Table.play g.table (Raw.program (game a h next k cv x i)) m = (g.raw,some z)) :
    ∃ n d pos l, i = some n ∧
      let b := a.block g.table cv x (BitVec.ofNat 64 n.val)
      let out := absorbPath g.table a.blocks cv (Frame.full (a.toFields x))
      b.1 = out.1 ∧
      Channel.log g.table m (out.2 ++ Channel.positionKeys g.table h k b) <+: g.raw ∧
      Verifier.Query.draw h k ((Counters.group g.table).1 b) = some (d,pos) ∧
      Sampling.Consistent g.table l ∧
      Drift.Table.play g.table (Raw.program (next d pos)) l = (g.raw,some z) := by
  change Drift.Table.play g.table _ (Channel.log g.table m (Channel.empty cv).calls) = _ at play
  rw [game,Channel.receive_eq _ _ _ _ ok] at play
  cases i with
  | none => cases (show (none : Option X) = some z from congrArg Prod.snd play)
  | some n =>
    have small : (BitVec.ofNat 64 n.val).toNat < 2^32 := by
      have lt : n.val < 2^32 := n.isLt
      rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
      exact lt
    dsimp only at play
    rw [Front.chain_play,Channel.position_eq _ _ _ _ _ ok,ite_eq_right (by omega)] at play
    let b := a.block g.table cv x (BitVec.ofNat 64 n.val)
    let t := Channel.prepare g.table (Channel.absorb g.table (Channel.empty cv) (a.bytes x)) 18
    let l := Channel.log g.table m (t.calls ++ Channel.positionKeys g.table h k b)
    change Drift.Table.play g.table (Raw.program (proceed next
      (Verifier.Query.draw h k ((Counters.group g.table).1 b)))) l = _ at play
    cases passed : Verifier.Query.draw h k ((Counters.group g.table).1 b) with
    | none =>
      rw [passed] at play
      cases (show (none : Option X) = some z from congrArg Prod.snd play)
    | some pair =>
      obtain ⟨d,p⟩ := pair
      rw [passed,proceed] at play
      have pre := extends_log g.table (Raw.program (next d p)) l
      rw [play] at pre
      refine ⟨n,d,p,l,rfl,?_,?_,passed,Channel.consistent _ ok _,play⟩
      · rw [a.fixed]; rfl
      · unfold l t at pre
        rw [Format.bytes,Frame.prepare _ _ _ a.fit] at pre
        exact pre

variable [Nonempty (Fin k ↪ Candidate bits)] (site : A → Positions bits k)
    (after : A → Block → Sample (Candidate bits) k → Flow)

def groupAt (ws : Fin a.blocks → Chunk) : Positions bits k where
  input b := (site (a.parse ws b)).input b
  named b := (site (a.parse ws b)).named b
  iso b := (site (a.parse ws b)).iso b
  width := h

def selector :=
  collect a.blocks fun ws => (groupAt a h site ws).ask fun b => after (a.parse ws b) b

theorem replay (live : Live g cv (selector a h site after))
    (ok : Sampling.Consistent g.table m)
    (play : Drift.Table.play g.table (Raw.program (game a h next k cv x i)) m = (g.raw,some z)) :
    ∃ n, i = some n ∧
      let b := a.block g.table cv x (BitVec.ofNat 64 n.val)
      ∃ y l,
        let u := reveal ((site x).iso b y)
        let d := Bridge.resume g.table b
        g.ideal.lookup ((site x).input b) = some y ∧ u.1 = 0 ∧ Live g d (after x b u) ∧
        Sampling.Consistent g.table l ∧
        Drift.Table.play g.table (Raw.program (next d (Finset.univ.map u.2))) l = (g.raw,some z) := by
  obtain ⟨n,d,p,l,eq,cvEq,cut,pass,consistent,done⟩ := run a h next ok play
  let b := a.block g.table cv x (BitVec.ofNat 64 n.val)
  let ws := Frame.full (a.toFields x)
  let out := absorbPath g.table a.blocks cv ws
  have pre : Channel.log g.table m out.2 <+: g.raw := by
    rw [Channel.log,List.foldl_append] at cut
    exact (Channel.log_prefix _ _ _).trans cut
  have path := recorded_path (cv := cv) (ws := ws) ok pre
  unfold selector at live
  have ready := live.collect path
  rw [← cvEq] at ready
  obtain ⟨y,look,tag,set,more⟩ := (groupAt a h site ws).success b ready ok cut pass
  have committed : d = Bridge.resume g.table b := by
    unfold Verifier.Query.draw at pass
    split at pass
    · obtain ⟨_,_,hit⟩ := Option.map_eq_some_iff.mp pass
      exact (congrArg Prod.fst hit).symm
    · contradiction
  have seen : ∃ v, g.ideal.lookup ((site (a.parse ws b)).input b) = some v ∧
      let u := reveal ((site (a.parse ws b)).iso b v)
      u.1 = 0 ∧ p = Finset.univ.map u.2 ∧ Live g d (after (a.parse ws b) b u) :=
    ⟨y,look,tag,set,more⟩
  have same : a.parse ws b = x := a.read _ _ _ _
  rw [same] at seen
  obtain ⟨v,hit,valid,ordered,last⟩ := seen
  rw [committed] at last done
  rw [ordered] at done
  exact ⟨n,eq,v,l,hit,valid,last,consistent,done⟩

end Query
end Ironwood.Boundary.Simulator.Flow
