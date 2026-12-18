import Boundary.Compression.OuterReceive

/-! The two nonterminal openings read a vector of folded scalars.
Authenticate their leaf batches and transport the disclosures and
the next running claim to ideal injection order in one step. -/
noncomputable section
namespace Ironwood.Boundary.Simulator.Flow.Linkage
open Drift Folding Security FieldStream Speculation Ironwood.Inner Outer PositionSwap Binary
open scoped Classical
set_option maxHeartbeats 1080000
set_option maxRecDepth 6600
set_option synthInstance.maxSize 6400

variable {s : Outer.Schedule} {b : Shape} {K X : Type}
    (fmt : Commitment.Layout (Cube s.shape.depth GF128)) (root : Digest)
    (L : Link GF128 s.Position K s.shape b s.queries)

abbrev Resume (b : Shape) (X : Type) :=
  WireIn → Digest → Binary.Sum GF128 b.m b.depth → Game (Option X)

def disclose (x : State GF128 s.shape 0) (next : Resume b X)
    (cv : Digest) (w : WireIn) (pos : Fin s.queries ↪ s.Position) : Game (Option X) :=
  match w.take s.queries with
  | none => .done none
  | some (y,v) => Channel.receive (fun t =>
    Opening.authenticate fmt root x.path pos y t v
      (draw s x fun u d c => next u d ((Link.batchAt (b := b) L.old.encode L.layout x pos y).mix c.2).claim))
    (Channel.empty cv) (Entry.fields (List.ofFn y))

def allowance {s : Outer.Schedule} (fmt : Commitment.Layout (Cube s.shape.depth GF128))
    (n : ℕ) :=
  s.queries + (Opening.price (s := s) fmt + (s.logN*s.queries + (price s n + 2)))

theorem disclose_cap (x : State GF128 s.shape 0) {next : Resume b X}
    (cv : Digest) (w : WireIn) (pos : Fin s.queries ↪ s.Position) {q : ℕ}
    (cap : ∀ u d c, (next u d c).within q) :
    (disclose fmt root L x next cv w pos).within (allowance (s := s) fmt x.count + q) := by
  dsimp only [disclose]
  split
  · trivial
  rw [allowance, Nat.add_assoc, Nat.add_assoc, Nat.add_assoc]
  refine Channel.receive_valid ?_ _ _ (by simp [Channel.empty]) ?_
  · intro t h
    apply Opening.within _ _ _ _ _ _ _ h
    intro state ss u valid short
    exact Squeeze.weaken (draw_cap s x (q := q) (fun _ _ _ => cap _ _ _) state ss u valid short)
      (by omega)
  · simp only [Channel.empty,List.length_nil,fields_len,List.length_ofFn]
    omega

variable (r : Linkage s b) (a : Online.Stamp) (z : Opened s b)
    {g : Context} {cv : Digest} {w : WireIn} {m : RawLog} {out : X}
    {go : Binary.Sum GF128 b.m b.depth → Flow} {next : Resume b X}

def combine (go : Binary.Sum GF128 b.m b.depth → Flow) : Flow :=
  r.mix a z fun y c => go ((L.batchWith z y).mix c.2).claim

theorem disclosed (small : price s z.prior.1.count < 2^64)
    (pos : Live g cv (combine L r a z go)) (ok : Sampling.Consistent g.table m)
    (run : Drift.Table.play g.table (Raw.program (disclose fmt root L z.prior.1 next cv w
      (sorted z.sample.2))) m = (g.raw,some out)) :
    ∃ (o : Online.Disclosure s) (id : Link.Trial) (c : Link.Mix z)
      (d : Digest) (v : WireIn) (l : RawLog),
      let claim := ((L.batchWith z o.values).mix c.2).claim
      (o.opening.check fmt root z.prior.1.path z.sample.2 o.values).replay
        (Online.raw g.ideal) = some True ∧
      ((r.lane a).localLog g.ideal).lookup (.outside (.weights z id)) = some c ∧
      c.1 = 0 ∧ Live g d (go claim) ∧ Sampling.Consistent g.table l ∧
      Drift.Table.play g.table (Raw.program (next v d claim)) l = (g.raw,some out) := by
  dsimp only [disclose] at run
  split at run
  · cases (show (none : Option X) = some out from congrArg Prod.snd run)
  rename_i y v _
  change Drift.Table.play g.table _ (Channel.log g.table m (Channel.empty cv).calls) = _ at run
  rw [Channel.receive_eq _ _ _ _ ok] at run
  obtain ⟨f,ss,t,u,o,len,hit,cut,stable,last⟩ :=
    Opening.accepted fmt root z.prior.1.path (sorted z.sample.2) y ok run
  unfold combine at pos
  obtain ⟨id,c,d,j,l,_,look,tag,after,good,done⟩ :=
    r.received a z (y := y) (f := f) small pos ok len cut stable last
  refine ⟨⟨reorder z.sample.2 o,y ∘ slot z.sample.2⟩,id,
    (c.1,c.2 ∘ LinkWeights.order z.prior.1 z.sample.2),d,j,l,?_,look,tag,after,good,?_⟩
  · exact (congrArg (fun h => Algo.replay h (Online.raw g.ideal))
      (same_check z.sample.2 o fmt root z.prior.1.path y)).trans hit
  · dsimp only [Link.batchWith]
    rw [LinkWeights.claim]
    exact done

end Ironwood.Boundary.Simulator.Flow.Linkage
