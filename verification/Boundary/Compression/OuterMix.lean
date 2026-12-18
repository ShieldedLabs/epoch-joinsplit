import Boundary.Compression.OuterAccess
import Boundary.Compression.OuterWindow
import Boundary.Compression.OuterWeights

/-! The final link challenge covers the old scalars, packed leaves and
the exact sibling prefix used in authentication. The selector recovers
the scalars in wire order and applies one permutation to the final
weight segment. -/
noncomputable section
namespace Ironwood.Boundary.Simulator.Flow
open Drift Folding Security FieldStream Speculation Ironwood.Inner Outer PositionSwap
open scoped Classical
set_option maxHeartbeats 1000000
set_option maxRecDepth 6500
set_option synthInstance.maxSize 6400

def Format.forMix (k : ℕ) : Format (Fin k → GF128) 13 :=
  let a := Format.vector k
  ⟨a.blocks,a.tail,by
      have fit := a.fit
      simpa [Frame.Fits] using fit,
    a.toFields,a.fromFields,a.recover⟩

theorem Format.forMix_bytes {k : ℕ} (x : Fin k → GF128) :
    (Format.forMix k).bytes x = Entry.fields (List.ofFn x) := Format.vector_bytes x

namespace Route
variable {Q : Type} {O : Q → Type} [DecidableEq Q] (r : Route Q O)
    (q : Block → Q) (named : ∀ k, nameOf (r.query (q k)) = direct (label k))
    (s : ∀ k, Split (O (q k))) (short : ∀ k, (s k).more < 2^64)
    (after : ∀ k, O (q k) → Flow)

def namedAsk :=
  r.ask q (fun k => by rw [named]; intro eq; contradiction) s short after

theorem namedRead {k : Block} {g : Context} {P : Channel.Table → Prop}
    (pos : Trail g k.1 (r.namedAsk q named s short after) P)
    (seen : Logged g k (s k).more) :
    let c := (s k).read g.table k
    (r.localLog g.ideal).lookup (q k) = some c ∧
      Live g (Bridge.resume g.table k) (after k c) := by
  unfold namedAsk at pos
  obtain ⟨hit,rest⟩ := r.read _ _ _ _ pos seen (by intro f _; rw [named,direct_matches])
  exact ⟨hit,rest.live⟩

end Route

namespace Linkage
variable {s : Outer.Schedule} {b : Shape} (r : Linkage s b) (a : Online.Stamp)
    (z : Opened s b)

def frame := Format.forMix (Opening.count s (Opening.siblings (sorted z.sample.2)))

def rawSplit (s : Outer.Schedule) (x : State GF128 s.shape 0) :=
  Split.link s.shape.anchors x.count s.queries

abbrev Readout (s : Outer.Schedule) := Fin s.queries → GF128

def price (s : Outer.Schedule) (n : ℕ) :=
  Split.workMore (s.shape.anchors+(n+s.queries))

def post (y : Block → Readout s) (small : price s z.prior.1.count < 2^64)
    (go : Readout s → Link.Mix z → Flow) : Flow :=
  (r.lane a).toRoute.namedAsk (fun k => .outside (.weights z (trialId k)))
    (r.weights a z)
    (fun _ => LinkWeights.values z.prior.1 z.sample.2) (fun _ => small)
    (fun k c => go (y k ∘ slot z.sample.2) c)

def collectMix {A : Type} (fmt : Format A 13) (extract : A → Readout s)
    (go : Readout s → Link.Mix z → Flow) : Flow :=
  if small : price s z.prior.1.count < 2^64 then
    collect fmt.blocks fun ws => r.post a z (fun k => extract (fmt.parse ws k)) small go
  else .stop

def mix (go : Readout s → Link.Mix z → Flow) : Flow :=
  r.collectMix a z (frame z) (Opening.first (Opening.siblings (sorted z.sample.2))) go

abbrev Next (s : Outer.Schedule) (x : State GF128 s.shape 0) (X : Type) :=
  Digest → (Fin (2^13) × (Link.Index x s.queries → GF128)) → Game (Option X)

variable {X : Type} {g : Context} {cv : Digest} {m : RawLog} {out : X}
    {go : Readout s → Link.Mix z → Flow} {next : Next s z.prior.1 X}

private theorem map_size {A B : Type} (s : Split A) (e : A ≃ B) :
    (s.map e).more = s.more := rfl

private theorem mapped {A B : Type} (s : Split A) (e : A ≃ B) (f : Channel.Table) (k : Block) :
    (s.map e).read f k = e (s.read f k) := rfl

theorem unpack (f : Channel.Table) (k : Block) :
    (LinkWeights.values z.prior.1 z.sample.2).read f k =
      let v := (rawSplit s z.prior.1).read f k
      (v.1,v.2 ∘ LinkWeights.order z.prior.1 z.sample.2) := by
  rw [LinkWeights.values,mapped]
  rfl

theorem posted {k : Block} {P : Channel.Table → Prop} {y : Block → Readout s}
    {small : price s z.prior.1.count < 2^64}
    (pos : Trail g k.1 (r.post a z y small go) P)
    (seen : Logged g k (LinkWeights.values z.prior.1 z.sample.2).more) :
    let v := (LinkWeights.values z.prior.1 z.sample.2).read g.table k
    ((r.lane a).localLog g.ideal).lookup (.outside (.weights z (trialId k))) = some v ∧
      Live g (Bridge.resume g.table k) (go (y k ∘ slot z.sample.2) v) := by
  exact (r.lane a).toRoute.namedRead (fun j => .outside (.weights z (trialId j)))
    (r.weights a z) (fun _ => LinkWeights.values z.prior.1 z.sample.2) (fun _ => small)
    (fun j c => go (y j ∘ slot z.sample.2) c) pos seen

theorem tag_zero {k : Block} (valid : Squeeze.valid 13 (g.table (key k 0))) :
    ((rawSplit s z.prior.1).read g.table k).1 = 0 := by
  have tag := (LinkWeights.tag z.prior.1 z.sample.2 g.table k).mpr valid
  rw [unpack] at tag
  exact Fin.ext tag

theorem mixed {A : Type} (fmt : Format A 13) (extract : A → Readout s) {x : A}
    {i : Link.Attempt} (small : price s z.prior.1.count < 2^64)
    (pos : Live g cv (r.collectMix a z fmt extract go)) (ok : Sampling.Consistent g.table m)
    (run : Drift.Table.play g.table (Raw.program (Squeeze.game (rawSplit s z.prior.1) 13 next cv
      (fmt.bytes x) (some (BitVec.ofNat 64 i.val)))) m = (g.raw,some out)) :
    ∃ (id : Link.Trial) (c : Link.Mix z) (d : Digest) (l : RawLog),
      id.1 = i ∧
      ((r.lane a).localLog g.ideal).lookup (.outside (.weights z id)) =
        some (c.1,c.2 ∘ LinkWeights.order z.prior.1 z.sample.2) ∧
      c.1 = 0 ∧
      Live g d (go (extract x ∘ slot z.sample.2)
        (c.1,c.2 ∘ LinkWeights.order z.prior.1 z.sample.2)) ∧
      Sampling.Consistent g.table l ∧
      Drift.Table.play g.table (Raw.program (next d c)) l = (g.raw,some out) := by
  rw [collectMix,dite_eq_left small] at pos
  obtain ⟨l,atBlock,pass⟩ := fmt.arrive (rawSplit s z.prior.1)
    (start := fun _ => cv) pos.trail (fun _ _ => rfl) ok run
  let k := fmt.block g.table cv x (BitVec.ofNat 64 i.val)
  let c := (rawSplit s z.prior.1).read g.table k
  have seen : Logged g k (LinkWeights.values z.prior.1 z.sample.2).more := by
    rw [LinkWeights.values,map_size]
    exact pass.seen
  have result := r.posted a z atBlock seen
  rw [unpack] at result
  obtain ⟨look,after⟩ := result
  have nonce : (trialId k).1 = i := attempt_eq _ (by decide : 0 < 13) i
  simp only [Format.read] at after
  exact ⟨trialId k,c,Bridge.resume g.table k,_,nonce,look,tag_zero z (g := g) (k := k) pass.tag,
    after,pass.consistent,pass.run⟩

end Linkage
end Ironwood.Boundary.Simulator.Flow
