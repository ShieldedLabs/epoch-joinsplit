import Rust.StageOpening
import Boundary.Compression.OuterReserve

/-! A successful nonterminal opening can be followed by any link
continuation. Return the state just before reading the weight nonce. -/
noncomputable section
namespace Ironwood.Verifier.Rust.Stage
open Aeneas Aeneas.Std Result
open epoch_joinsplit epoch_joinsplit.field.gf128
open DriftLab Folding Binary Ironwood.Outer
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

theorem link (f : Channel.Table) {r w} (aligned : Wire.Aligned r w)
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
      ys.val = List.ofFn y ∧ Wire.Aligned last u ∧ First.Tracks t out ∧
      ∀ {K X : Type} (L : Link F128 s.Position K s.shape b s.queries) (next : Linkage.Resume b X),
        let trial := w.nonce (2^32)
        Table.play f (Raw.program (Flow.Query.game (Format.vector b.anchors)
          (by have := p.small; omega : s.logN ≤ 64)
          (fun d => Flow.ordered s.queries (Linkage.disclose (layout p) (OuterMerkle.toDigest root)
            L x next d ((trial.map Prod.snd).getD w))) s.queries cv anchors (trial.map Prod.fst)))
          (Channel.log f l prior) =
        Table.play f (Raw.program (weights s x (fun v d a =>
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
