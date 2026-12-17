import Rust.StageOpening
import Rust.Evaluation
import Boundary.Compression.OuterTerminal

/-! The last opening computes its values locally from the reconstructed
word and the prepared domain. No evaluation comes from the proof. -/
noncomputable section
namespace Ironwood.Verifier.Rust.Stage
open Aeneas Aeneas.Std Result WP
open epoch_joinsplit epoch_joinsplit.field.gf128
open DriftLab Folding Binary Ironwood.Outer
open Ironwood.Security (Key Game Digest)
open Ironwood.Boundary Simulator Simulator.Flow
open EntryCodec (Live)
open scoped Classical
set_option maxHeartbeats 1500000
set_option maxRecDepth 7000
set_option synthInstance.maxSize 6400

variable {code : outer.encoder.Encoder} (p : Parameters code Third.schedule 8)
    {word : Slice F128} {h : Last.Column}
    (table : Native.Table Third.shape.m Third.schedule.logN code.domain)
    (packed : word.val = List.ofFn (h Fin.elim0 ∘ (Coding.index 7).symm))

include p table packed in
private theorem computed {ids : Indices} {ys : Values} (pos : Last.Pos)
    (order : ids.val = List.ofFn fun j => Positions.index p.small (pos j))
    (run : code.domain.terminal_values word ids.deref = ok ys) :
    ys.val = List.ofFn (Last.values h ∘ pos) := by
  let eval (j : Usize) : F128 :=
    if hj : j.val < Third.schedule.positions then Last.values h ⟨j.val,hj⟩ else 0
  have at_index (i : Third.schedule.Position) : eval (Positions.index p.small i) = Last.values h i := by
    exact dite_eq_left i.isLt
  have data : ids.deref.val = List.ofFn fun j => Positions.index p.small (pos j) := by
    simpa [alloc.vec.Vec.deref] using order
  have spec : ∀ i ∈ ids.deref.val, code.domain.terminal_value word i ⦃ z => z = eval i ⦄ := by
    rw [data]
    intro i hi
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hi
    rw [at_index]
    exact table.evaluate (s := Third.schedule) (by decide) (by decide) (by decide)
      (pos j) _ rfl word (h Fin.elim0) packed
  have eq := Draw.post run (Native.terminal_values _ _ _ eval spec)
  simpa only [data,List.map_ofFn,Function.comp_def,at_index] using eq

include p table packed in
theorem last (id : code.id.bv = 2) (f : Channel.Table) {r w} (aligned : Wire.Aligned r w)
    (fmt : Format (Terminal.Tail F128) 18) (tail : Terminal.Tail F128) (cv : Digest)
    {prior : List Key} {c : Live}
    (tracked : Wire.Following prior (Channel.absorb f (Channel.empty cv) (fmt.bytes tail)) c)
    (x : Terminal.Exit F128) {folds : Slice F128} (coins : folds.val = Verifier.Leaf.draws x.path)
    {root : Wire.Digest} {ids : Indices} {ys : Values} {last out}
    (run : outer.protocol.verify_open_stage (Framing.keyOracle f) r c code root folds (some word) =
      ok (.Ok (ids,ys),last,out)) {l : Speculation.RawLog} (ok : Sampling.Consistent f l) :
    ∃ u t, Wire.Aligned last u ∧ First.Tracks t out ∧
      ∀ {X : Type} (finish : Last.End X),
        let trial := w.nonce (2^32)
        Table.play f (Raw.program (Flow.Query.game fmt Last.width
          (fun d => Flow.ordered Third.schedule.queries (Last.authenticate x (OuterMerkle.toDigest root)
            h finish d ((trial.map Prod.snd).getD w))) Third.schedule.queries cv tail (trial.map Prod.fst)))
          (Channel.log f l prior) =
        (Channel.log f l out.oracle,if x.ordinary.holds h then some (finish u h) else none) := by
  obtain ⟨len,next,live,query,eval,opened⟩ := calls f code root folds (some word) run
  obtain ⟨v,d,pos,move,order,stored,play⟩ :=
    Wire.query aligned f fmt tail cv tracked code.shape p.height p.queries p.work p.small p.fit
      query (len.trans p.queries)
  have fresh : Wire.Following live.oracle (Channel.empty d) live := ⟨stored,(List.append_nil _).symm⟩
  obtain ⟨u,t,advanced,final,proof⟩ := Opened.play p f x.path pos (Last.values h ∘ pos)
    order (computed p table packed pos order eval) coins move fresh opened ok
  refine ⟨u,t,advanced,final,?_⟩
  intro X finish trial
  refine (play (Last.authenticate x (OuterMerkle.toDigest root) h finish) l ok).trans ?_
  have fmtEq : layout p = Commitment.LaneCodec.third := by
    unfold layout
    rw [id]
    rfl
  specialize proof (fun j _ => if x.ordinary.holds h then Game.done (some (finish j h))
    else Game.done none) (fun _ _ _ => rfl)
  rw [fmtEq] at proof
  refine proof.trans ?_
  split <;> rfl

end Ironwood.Verifier.Rust.Stage
