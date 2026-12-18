import Rust.StageOpening
import Rust.OuterDraw
import Boundary.Compression.OuterReserve

/-! A successful nonterminal opening can be followed by any link
continuation. Return the state just before reading the weight nonce. -/
noncomputable section
namespace Ironwood.Verifier.Rust.Stage
variable {origin : ByteArray}
open Aeneas Aeneas.Std Result
open epoch_joinsplit epoch_joinsplit.field.gf128
open Drift Folding Binary Ironwood.Outer
open Ironwood.Security (Key Game Digest)
open Ironwood.Boundary Simulator Simulator.Flow
open EntryCodec (Live)
open scoped Classical
set_option maxHeartbeats 1500000
set_option maxRecDepth 7000
set_option synthInstance.maxSize 6400

variable {code : outer.encoder.Encoder} {s : Outer.Schedule} {n : ℕ}
    (p : Parameters code s n)

def weights {X : Type} (s : Outer.Schedule) (x : State F128 s.shape 0)
    (next : WireIn → Linkage.Next s x X) (u : WireIn) (t : Channel.State) : Game (Option X) :=
  let offer := u.nonce (2^32)
  match offer.map (fun q => BitVec.ofNat 64 q.1.val) with
  | none => .done none
  | some nonce => Squeeze.prepare (Linkage.rawSplit s x) 13
      (next ((offer.map Prod.snd).getD u)) t nonce

/-- The verifier splits the sampled vector after the pending equations.
Those equations list the anchors first, then the probes in fold order. -/
def weightFields (x : State F128 s.shape 0) (a : Link.Index x s.queries → F128) :=
  List.ofFn (fun i => a (.inl i)) ++
    (List.ofFn (fun i => a (.inr (.inl i))) ++ List.ofFn (fun i => a (.inr (.inr i))))

theorem drawWeights (f : Channel.Table) {r w} (aligned : Wire.Aligned origin r w)
    {t : Channel.State} {c : Live} (tracked : First.Tracks t c)
    (x : State F128 s.shape 0) (k : Usize)
    (size : k.val = s.shape.anchors + (x.count + s.queries))
    {v : Values} {last out}
    (draw : outer.exchange.read_and_draw_bounded (First.methods f) r c 13#u32 k
      4#usize 4294967296#u64 = ok (.Ok v,last,out)) :
    ∃ (u : WireIn) (d : Digest) (a : Fin (2^13) × (Link.Index x s.queries → F128)),
      Wire.Aligned origin last u ∧ Framing.Stored (Channel.empty d out.oracle) out.channel ∧
      v.val = weightFields (s := s) x a.2 ∧
      ∀ {X : Type} (next : WireIn → Linkage.Next s x X) l, Sampling.Consistent f l →
        Drift.Table.play f (Raw.program (weights s x next w t)) (Channel.log f l t.calls) =
        Drift.Table.play f (Raw.program (next u d a)) (Channel.log f l out.oracle) := by
  have h := Wire.bounded aligned f tracked 13#u32 (by decide) (by decide) k 4294967296#u64 draw
  rw [size] at h
  obtain ⟨i,u,d,z,nonce,moved,fields,stored,play⟩ := h
  let index : Link.Index x s.queries ≃ Fin (s.shape.anchors + (x.count + s.queries)) :=
    (Equiv.sumCongr (Equiv.refl _) finSumFinEquiv).trans finSumFinEquiv
  refine ⟨u,d,(z.1,z.2 ∘ index),moved,stored,?_,?_⟩
  · rw [fields,List.ofFn_add,List.ofFn_add]
    rfl
  · intro X next l ok
    change w.nonce (2^32) = some (i,u) at nonce
    simp only [weights,nonce,Option.map_some,Option.getD_some]
    exact play (fun cv y => next u cv (y.1,y.2 ∘ index)) l ok

theorem link (f : Channel.Table) {r w} (aligned : Wire.Aligned origin r w)
    {b : Shape} (anchors : Fin b.anchors → F128) (cv : Digest)
    {prior : List Key} {c : Live}
    (tracked : Wire.Following prior
      (Channel.absorb f (Channel.empty cv) (Entry.fields (List.ofFn anchors))) c)
    (x : State F128 s.shape 0) {folds : Slice F128} (coins : folds.val = Verifier.Leaf.draws x.path)
    {root : Wire.Digest} {ids : Indices} {ys : Values} {last out}
    (run : outer.protocol.verify_open_stage (Framing.keyOracle f) r c code root folds none =
      ok (.Ok (ids,ys),last,out)) {l : Speculation.RawLog} (ok : Sampling.Consistent f l) :
    ∃ (pos : Fin s.queries ↪ s.Position) (y : Fin s.queries → F128) (u : WireIn) (t : Channel.State),
      ids.val = List.ofFn (fun j => Positions.index p.small (pos j)) ∧
      ys.val = List.ofFn y ∧ Wire.Aligned origin last u ∧ First.Tracks t out ∧
      ∀ {K X : Type} (L : Link F128 s.Position K s.shape b s.queries) (next : Linkage.Resume b X),
        let trial := w.nonce (2^32)
        Drift.Table.play f (Raw.program (Flow.Query.game (Format.vector b.anchors)
          (by have := p.small; omega : s.logN ≤ 64)
          (fun d => Flow.ordered s.queries (Linkage.disclose (layout p) (OuterMerkle.toDigest root)
            L x next d ((trial.map Prod.snd).getD w))) s.queries cv anchors (trial.map Prod.fst)))
          (Channel.log f l prior) =
        Drift.Table.play f (Raw.program (weights s x (fun v d a =>
          next v d ((Link.batchAt (b := b) L.old.encode L.layout x pos y).mix a.2).claim) u t))
          (Channel.log f l out.oracle) := by
  obtain ⟨len,next,live,query,mid,after,read,opened⟩ := calls f code root folds none run
  rw [← Format.vector_bytes] at tracked
  obtain ⟨v,d,pos,move,order,stored,play⟩ :=
    Wire.query aligned f (Format.vector b.anchors) anchors cv tracked code.shape p.height
      p.queries p.work p.small p.fit query (len.trans p.queries)
  have fresh : Wire.Following live.oracle (Channel.empty d) live := ⟨stored,(List.append_nil _).symm⟩
  have data := Wire.following_fields move f fresh _ read
  rw [p.queries] at data
  obtain ⟨y,j,parse,values,offset,seen⟩ := data
  obtain ⟨u,t,advanced,final,proof⟩ :=
    Opened.play p f x.path pos y order values coins offset seen opened ok
  refine ⟨pos,y,u,t,order,values,advanced,final,?_⟩
  intro K X L next trial
  refine (play (Linkage.disclose (layout p) (OuterMerkle.toDigest root) L x next) l ok).trans ?_
  dsimp only [Linkage.disclose]
  simp only [parse]
  erw [Channel.receive_eq f _ (Channel.empty d) _ (Channel.consistent f ok live.oracle)]
  exact proof (weights s x (fun v d a =>
    next v d ((Link.batchAt (b := b) L.old.encode L.layout x pos y).mix a.2).claim))
    (fun _ _ _ => rfl)

end Ironwood.Verifier.Rust.Stage
