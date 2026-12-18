import Boundary.Compression.PositionOrder
import Boundary.Compression.OuterAccess
import Boundary.Compression.OuterAuthenticate

/-! Terminal sampling is keyed by the last exit and the 96 field
suffix. The verifier computes its own scalars. On the final path it
still absorbs all consumed siblings before testing the running claim. -/
noncomputable section
namespace Ironwood.Boundary.Simulator.Flow.Last
open Drift Folding Security FieldStream Speculation Ironwood.Inner Outer PositionSwap Binary
open Outer.Terminal
open scoped Classical
set_option maxHeartbeats 1000000
set_option maxRecDepth 6400
set_option synthInstance.maxSize 6600

variable (a b c : Online.Stamp) (x : Exit GF128)

def site (t : Terminal.Tail GF128) : Positions Third.schedule.logN Third.schedule.queries where
  input k := ⟨.terminal a b c,.inl (x,t,trialId k)⟩
  named _ := rfl
  iso _ := Equiv.refl _
  width := by decide

theorem possible : Nonempty (Fin Third.schedule.queries ↪ Candidate Third.schedule.logN) :=
  ⟨Fin.castLEEmb (by decide : Third.schedule.queries ≤ 2^Third.schedule.logN)⟩

attribute [local instance] possible

def selector (fmt : Format (Terminal.Tail GF128) 18) :=
  Query.selector fmt (by decide : Third.schedule.logN ≤ 64)
    (site a b c x) (fun _ _ _ => .stop)

abbrev Pos := Fin Third.schedule.queries ↪ Third.schedule.Position
abbrev Column := Outer.Terminal.Column GF128
abbrev End (X : Type) := WireIn → Column → X

def values (h : Column) (i : Third.schedule.Position) :=
  RS.exitCode.encode (h Fin.elim0) i

variable {X : Type} (root : Digest) (h : Column) (finish : End X)

def check : Opening.Continue X := fun u ss w =>
  Channel.receive (fun _ => if x.ordinary.holds h then .done (some (finish w h))
    else .done none) u (ss.flatMap Entry.rootBytes)

def authenticate (cv : Digest) (w : WireIn) (e : Pos) : Game (Option X) :=
  Opening.authenticate (s := Third.schedule) Commitment.LaneCodec.third root x.path e
    (values h ∘ e) (Channel.empty cv) w (check x h finish)

theorem cost (cv : Digest) (w : WireIn) (e : Pos) :
    (authenticate x root h finish cv w e).within
      (Opening.price (s := Third.schedule) Commitment.LaneCodec.third +
        (Third.schedule.logN*Third.schedule.queries+0)) := by
  apply Opening.within _ _ _ _ _ _ _ (by simp [Channel.empty])
  intro u ss v valid short
  refine Channel.receive_within ?_ _ _ valid ?_
  · intro t
    split <;> trivial
  · have length : (ss.flatMap Entry.rootBytes).length = 32*ss.length := by
      induction ss with
      | nil => rfl
      | cons d ds ih =>
        rw [List.flatMap_cons,List.length_append,Successor.small,ih (by simp at short; omega),
          List.length_cons,Nat.mul_succ,Nat.add_comm]
    rw [length]
    omega

variable {g : Context} {cv : Digest} {w : WireIn} {m : RawLog} {out : X}

theorem authenticated (e : Pos) (ok : Sampling.Consistent g.table m)
    (run : Drift.Table.play g.table (Raw.program (authenticate x root h finish cv w (sorted e))) m =
      (g.raw,some out)) :
    ∃ (o : Commitment.Opening GF128 Third.schedule) (v : WireIn),
      (o.check Commitment.LaneCodec.third root x.path e (values h ∘ e)).replay (Online.raw g.ideal) =
        some True ∧ x.ordinary.holds h ∧ out = finish v h := by
  obtain ⟨_,ss,v,l,o,_,hit,cut,stable,done⟩ := Opening.accepted (s := Third.schedule)
    Commitment.LaneCodec.third root x.path (sorted e) (values h ∘ sorted e)
    (state := Channel.empty cv) ok run
  unfold check at done
  have effect {u : Channel.State} {bs : Channel.Bytes}
      {k : Option X} (play : Drift.Table.play g.table
        (Raw.program (Channel.receive (fun _ => .done k) u bs)) l = (g.raw,some out)) :
      k = some out := by
    clear done cut
    induction bs generalizing l u with
    | nil => exact congrArg Prod.snd play
    | cons b bs ih =>
      rw [Channel.receive] at play
      split at play
      · rw [Sampling.ask _ _ _ _ stable] at play
        exact ih _ (Sampling.kept _ stable _) play
      · exact ih l stable play
  by_cases valid : x.ordinary.holds h
  · simp only [valid,ite_true] at done
    have eq := Option.some.inj (effect done)
    refine ⟨reorder e o,v,?_,valid,eq.symm⟩
    have perm : values h ∘ e = (values h ∘ sorted e) ∘ slot e := by
      funext i
      simp [at_slot]
    rw [perm]
    erw [same_check e o Commitment.LaneCodec.third root x.path (values h ∘ sorted e)]
    exact hit
  · simp only [valid,ite_false] at done
    cases effect done

end Ironwood.Boundary.Simulator.Flow.Last
