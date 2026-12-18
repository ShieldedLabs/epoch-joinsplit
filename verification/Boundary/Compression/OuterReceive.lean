import Boundary.Compression.OuterMix
import Boundary.Compression.OuterAuthenticate

/-! An authentication terminates between absorbing the leaf fields and
absorbing the siblings. Recover one weight trial across that cut. -/
noncomputable section
namespace Ironwood.Boundary.Simulator.Flow
open Drift Folding Security FieldStream Speculation Ironwood.Inner Outer PositionSwap
open scoped Classical
set_option maxHeartbeats 1050000
set_option maxRecDepth 6200
set_option synthInstance.maxSize 6200

namespace Opening

theorem pack {s : Outer.Schedule} (y : Fin s.queries → GF128)
    (f : Fronts s) (ss : List Digest) {n : ℕ} (len : ss.length = n) :
    ∃ x : Fin (count s n) → GF128, first n x = y ∧
      (Format.forMix _).bytes x =
        Entry.fields (List.ofFn y) ++ Entry.fields (List.ofFn f) ++ ss.flatMap Entry.rootBytes := by
  subst n
  exact ⟨bundle y f ss,first_eq y f ss,(Format.forMix_bytes _).trans (bundle_bytes y f ss)⟩

end Opening

namespace Linkage
variable {s : Outer.Schedule} {b : Shape} {X : Type}
    (r : Linkage s b) (a : Online.Stamp) (z : Opened s b)

def draw (s : Outer.Schedule) (x : State GF128 s.shape 0)
    (next : WireIn → Next s x X) : Opening.Continue X := fun state ss w =>
  let offer := w.nonce (2^32)
  Squeeze.continueAt (rawSplit s x) 13
    (next ((offer.map Prod.snd).getD w)) state (ss.flatMap Entry.rootBytes)
    (offer.map fun p => BitVec.ofNat 64 p.1.val)

theorem siblings_bytes (ss : List Digest) :
    (ss.flatMap Entry.rootBytes).length = 32*ss.length := by
  induction ss with
  | nil => rfl
  | cons d ss ih =>
    rw [List.flatMap_cons,List.length_append,Successor.small,ih,List.length_cons,Nat.mul_succ,
      Nat.add_comm]

theorem draw_cap (s : Outer.Schedule) (x : State GF128 s.shape 0)
    {next : WireIn → Next s x X} {q : ℕ}
    (cap : ∀ w d c, (next w d c).within q)
    (state : Channel.State) (ss : List Digest) (w : WireIn)
    (valid : state.pending.length ≤ 64) (short : ss.length ≤ s.logN*s.queries) :
    (draw s x next state ss w).within (s.logN*s.queries+((price s x.count+1+q)+1)) := by
  apply Squeeze.cost_after _ _ _ _ _ _ valid _ (cap _)
  rw [siblings_bytes]
  omega

variable {g : Context} {cv : Digest} {m l : RawLog} {out : X}
    {go : Readout s → Link.Mix z → Flow} {next : WireIn → Next s z.prior.1 X}
    {y : Readout s} {f : Opening.Fronts s} {ss : List Digest} {w : WireIn}

def absorbed (s : Outer.Schedule) (t : Channel.Table) (cv : Digest)
    (y : Readout s) (f : Opening.Fronts s) :=
  Channel.absorb t (Channel.absorb t (Channel.empty cv) (Entry.fields (List.ofFn y)))
    (Entry.fields (List.ofFn f))

theorem received (small : price s z.prior.1.count < 2^64)
    (pos : Live g cv (r.mix a z go)) (ok : Sampling.Consistent g.table m)
    (len : ss.length = Opening.siblings (sorted z.sample.2))
    (pre : Channel.log g.table m (absorbed s g.table cv y f).calls <+: l)
    (stable : Sampling.Consistent g.table l)
    (run : Drift.Table.play g.table (Raw.program (draw s z.prior.1 next
      (absorbed s g.table cv y f) ss w)) l = (g.raw,some out)) :
    ∃ (id : Link.Trial) (c : Link.Mix z) (d : Digest) (v : WireIn) (u : RawLog),
      w.nonce (2^32) = some (id.1,v) ∧
      ((r.lane a).localLog g.ideal).lookup (.outside (.weights z id)) =
        some (c.1,c.2 ∘ LinkWeights.order z.prior.1 z.sample.2) ∧
      c.1 = 0 ∧ Live g d (go (y ∘ slot z.sample.2)
        (c.1,c.2 ∘ LinkWeights.order z.prior.1 z.sample.2)) ∧
      Sampling.Consistent g.table u ∧
      Drift.Table.play g.table (Raw.program (next v d c)) u = (g.raw,some out) := by
  have start : absorbed s g.table cv y f = Channel.absorb g.table (Channel.empty cv)
      (Entry.fields (List.ofFn y) ++ Entry.fields (List.ofFn f)) := (Channel.append ..).symm
  dsimp only [draw] at run
  rw [Squeeze.after_eq _ _ _ _ _ _ start ok stable pre] at run
  obtain ⟨x,old,bytes⟩ := Opening.pack y f ss len
  rw [← bytes] at run
  cases e : w.nonce (2^32) with
  | none =>
    simp only [e,Option.map_none] at run
    obtain ⟨_,impossible,_⟩ := Squeeze.accepted _ _ _ stable run
    contradiction
  | some p =>
    obtain ⟨i,v⟩ := p
    rw [e] at run
    dsimp only [Option.map_some,Option.getD_some] at run
    obtain ⟨id,c,d,u,nonce,look,tag,after,good,done⟩ :=
      r.mixed a z (frame z) (Opening.first (Opening.siblings (sorted z.sample.2)))
        (x := x) (i := i) (next := next v) small pos stable run
    rw [old] at after
    exact ⟨id,c,d,v,u,by rw [nonce],look,tag,after,good,done⟩

end Linkage
end Ironwood.Boundary.Simulator.Flow
