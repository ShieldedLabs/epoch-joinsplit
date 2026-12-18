import Rust.FoldMessage

/-! One coherent replay from the first header byte through the fold
nonce. The two squeezes see exactly the intervening answers in order. -/
noncomputable section
namespace Ironwood.Verifier.Rust.Wire
variable {origin : ByteArray}
open Aeneas Aeneas.Std Result
open epoch_joinsplit epoch_joinsplit.field.gf128
open Ironwood.Boundary Simulator Simulator.Flow
open EntryCodec (Live)
open Anchors (Values)
open Ironwood.Security (Game)
open Drift Folding
set_option maxHeartbeats 1300000
set_option maxRecDepth 6400

theorem foldTranscript {r w} (aligned : Aligned origin r w) (f : Channel.Table)
    {c : Live} {cv : Security.Digest} (start : Framing.Stored (Channel.empty cv) c.channel)
    (s : Shape) (n : ℕ) (small : s.workBits + 7 < 64) (positive : 0 < s.workBits)
    {head count dim width k : Usize} {bits : U32}
    (size : head.val = 2+s.anchors) (num : count.val = s.fresh n)
    (coord : dim.val = n+s.m) (len : width.val = 2*s.fresh n)
    (work : bits.val = s.workBits) (amount : k.val = Split.count s n)
    {header answers coins : Values} {points : alloc.vec.Vec Values}
    {r₁ r₂ reader : codec.WireReader} {c₁ c₂ c₃ after : Live}
    (read : outer.exchange.read_and_observe_fields (First.methods f) r c head =
      ok (.Ok header,r₁,c₁))
    (ask : outer.exchange.sample_points (First.methods f) c₁ count dim =
      ok (.Ok points,c₂))
    (reply : outer.exchange.read_and_observe_fields (First.methods f) r₁ c₂ width =
      ok (.Ok answers,r₂,c₃))
    (draw : outer.exchange.read_fold_coins (First.methods f) r₂ c₃ bits k =
      ok (.Ok coins,reader,after)) :
    ∃ (h : Outer.Wire.Header F128 s) (p : Points F128 s n) (e : Reply F128 s n)
        (z : Coins F128 s n) (d : Security.Digest) (u : WireIn),
      header.val = headerData h ∧
      points.val.map alloc.vec.Vec.val = List.ofFn (fun i => coordinates (p i)) ∧
      answers.val = Fold.pairs e ∧ coins.val = coefficients (s := s) (n := n) z ∧
      Aligned origin reader u ∧ Framing.Stored (Channel.empty d) after.channel ∧
      ∀ {D X : Type} {O : D → Type} (lane : Lane s O) (x : State F128 s (n+1))
          (go : Lane.Then s n X) l, Sampling.Consistent f l →
        Drift.Table.play f (Raw.program (lane.oneGame x cv w go)) (Channel.log f l c.oracle) =
        Drift.Table.play f (Raw.program (if z.2.1 = 1 then .done none else
          go d u (Folding.advance x h.packet p e z))) (Channel.log f l after.oracle) := by
  have initial : Following c.oracle (Channel.empty cv) c := ⟨start,(List.append_nil _).symm⟩
  obtain ⟨h,t,hread,data,move,seen⟩ := message aligned f initial (Format.header s)
    headerData (Format.header_bytes s) (headerOrder s) head
    (by simp only [Format.header,Format.plain]; omega) read
  have sampled := sample f (following_iff.mp seen) count dim s.m n coord ask
  rw [num] at sampled
  obtain ⟨a,p,coords,kept,play⟩ := sampled
  have fresh : Following c₂.oracle (Channel.empty a) c₂ :=
    ⟨⟨kept.bound,kept.cv,kept.len,kept.data⟩,(List.append_nil _).symm⟩
  obtain ⟨e,v,eread,pairs,advanced,follow⟩ := message move f fresh (Format.pairs s n positive)
    Fold.pairs (Format.pair_bytes s positive) (pairOrder s n positive) width
    (by simp only [Format.pairs]; omega) reply
  obtain ⟨i,u,d,z,nonce,last,values,stored,close⟩ :=
    foldDraw advanced f a _ follow s n bits positive small work k amount draw
  refine ⟨h,p,e,z,d,u,data,coords,pairs,values,last,
    ⟨stored.bound,stored.cv,stored.len,stored.data⟩,?_⟩
  intro D X O lane x go l ok
  simp only [Lane.oneGame,hread,Squeeze.game]
  erw [Channel.receive_eq f _ (Channel.empty cv) _ (Channel.consistent f ok c.oracle)]
  specialize play (fun b q => lane.endGame x h q b t go) l ok
  simp only [prepend,Channel.log,List.foldl_append] at play
  refine play.trans ?_
  simp only [Lane.endGame,eread,nonce]
  exact close (fun y b => if b.2.1 = 1 then .done none else go y u (Folding.advance x h.packet p e b)) l ok

end Ironwood.Verifier.Rust.Wire
