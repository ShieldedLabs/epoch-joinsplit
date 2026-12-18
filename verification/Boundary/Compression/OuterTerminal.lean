import Boundary.Compression.OuterLast
import Boundary.Compression.OuterSorted

/-! Singular terminal systems and missing trial nonces still absorb
the 96 transmitted coordinates, then reject before any position draw. -/
noncomputable section
namespace Ironwood.Boundary.Simulator.Flow.Last
open Drift Folding Security FieldStream Speculation Ironwood.Inner Outer PositionSwap Binary
open scoped Classical
set_option maxHeartbeats 1200000
set_option maxRecDepth 6600
set_option synthInstance.maxSize 6400

variable (query : Format (Terminal.Tail GF128) 18) {X : Type} (a b c : Online.Stamp) (x : Terminal.Exit GF128)
    (root : Digest) (finish : End X)

abbrev width : Third.schedule.logN ≤ 64 := by decide

def game (cv : Digest) (w : WireIn) : Game (Option X) :=
  match w.take 96 with
  | none => .done none
  | some (t,v) =>
    match Terminal.reconstruct x t with
    | none => Query.game query width (fun _ _ => .done none)
        Third.schedule.queries cv t none
    | some h =>
      let attempt := v.nonce (2^32)
      let u := (attempt.map Prod.snd).getD v
      Query.game query width
        (fun d => ordered Third.schedule.queries (authenticate x root h finish d u))
        Third.schedule.queries cv t (attempt.map Prod.fst)

def bill := Opening.price (s := Third.schedule) Commitment.LaneCodec.third +
    (Third.schedule.logN*Third.schedule.queries+0)

def price := query.blocks + (10 + bill)

theorem budget (go : Digest → Finset Third.schedule.Position → Game (Option X))
    (cv : Digest) (t : Terminal.Tail GF128) (i : Option Link.Attempt)
    (cap : ∀ d p, (go d p).within bill) :
    (Query.game query width go Third.schedule.queries cv t i).within (price query) :=
  Squeeze.weaken (m := price query) (Query.within query width go (k := Third.schedule.queries)
    (q := bill) cv t i cap) (by exact le_rfl)

attribute [local irreducible] Query.game
theorem within (cv : Digest) (w : WireIn) :
    (game query x root finish cv w).within (price query) := by
  dsimp only [game]
  split
  · trivial
  split
  · refine budget query _ _ _ _ ?_
    intro _ _
    trivial
  · refine budget query _ _ _ _ ?_
    intro d pos
    exact ordered_cap (cost _ _ _ _ _ _) pos

variable {g : Context} {cv : Digest} {w : WireIn} {m : RawLog} {out : X}

theorem ask {t : Terminal.Tail GF128} {k : Block} {y : Online.Oracle ((site a b c x t).input k)}
    (look : g.ideal.lookup ((site a b c x t).input k) = some y) :
    (Terminal.ask Routes.Closed x t (trialId k)).replay
        (Outer.Family.slice g.ideal (.terminal a b c)) =
      some (Link.reveal ((site a b c x t).iso k y)) := by
  have hit := (Outer.Family.lookup g.ideal (.terminal a b c) (.inl (x,t,trialId k))).trans look
  rw [Terminal.ask,Algo.replay]
  erw [hit]
  rfl

attribute [local instance] possible

theorem replay (valid : x.ok) (live : Live g cv (selector a b c x query))
    (ok : Sampling.Consistent g.table m)
    (run : Drift.Table.play g.table (Raw.program (game query x c.root finish cv w)) m = (g.raw,some out)) :
    ∃ (t : Terminal.Message GF128) (o : Commitment.Opening GF128 Third.schedule) (v : WireIn),
      Online.ClosedOut g.ideal a b c x t o ∧
      ∀ h, Terminal.reconstruct x t.1 = some h → out = finish v h := by
  dsimp only [game] at run
  split at run
  · cases (show (none : Option X) = some out from congrArg Prod.snd run)
  rename_i t v _
  split at run
  · obtain ⟨_,_,_,_,eq,_⟩ := Query.run _ _ _ ok run
    contradiction
  rename_i h recov
  unfold selector at live
  obtain ⟨i,_,y,l,look,tag,_,stable,done⟩ := Query.replay query width _
    (site a b c x) (fun _ _ _ => .stop) live ok run
  let k := query.block g.table cv t (BitVec.ofNat 64 i.val)
  let e := (Link.reveal ((site a b c x t).iso k y)).2
  erw [ordered_eq _ e] at done
  obtain ⟨o,u,hit,held,eq⟩ := authenticated x c.root h finish e stable done
  obtain ⟨_,_,anchors,fresh⟩ := (Terminal.reconstruct_iff x t h).mp recov
  refine ⟨(t,trialId k),o,u,⟨h,_,recov,ask a b c x (k := k) (t := t) look,
    tag,⟨valid,held,anchors,fresh⟩,hit⟩,?_⟩
  intro col found
  obtain rfl := Option.some.inj (recov.symm.trans found)
  exact eq

end Ironwood.Boundary.Simulator.Flow.Last
