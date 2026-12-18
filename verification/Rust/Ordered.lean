import Rust.History
import Boundary.Compression.OuterSorted
import Boundary.Compression.OuterQuery

/-! The query consumes the preceding field message and a four-byte nonce.
The position sampler returns a set. Rust visits exactly the increasing
enumeration used by the game, including when a candidate was repeated. -/
noncomputable section
namespace Ironwood.Verifier.Rust
variable {origin : ByteArray}
open Aeneas Aeneas.Std Result
open epoch_joinsplit epoch_joinsplit.codec
open Ironwood.Boundary Simulator Simulator.Flow
open Ironwood.Security (Key Digest Game)
open EntryCodec (Live)
set_option maxHeartbeats 950000
set_option maxRecDepth 5000

namespace Positions

theorem enumeration {b n : ℕ} (small : b < 32)
    (ps : Finset (Fin (2^b))) (size : ps.card = n) :
    wire small ps = List.ofFn (fun i => index small (ps.orderEmbOfFin size i)) := by
  have order : ∀ a ∈ ps, ∀ b ∈ ps, a ≤ b ↔ index small a ≤ index small b :=
    fun _ _ _ _ => Iff.rfl
  rw [wire,← Finset.map_sort _ _ _ _ order,
    ← Finset.listMap_orderEmbOfFin_finRange ps size, List.map_map,List.ofFn_eq_map]
  rfl

end Positions

namespace Wire

theorem query {r w} (aligned : Aligned origin r w) (f : Channel.Table)
    {A : Type} (fmt : Format A 18) (msg : A) (cv : Security.Digest)
    {prior : List Key} {c : Live}
    (tracked : Following prior (Channel.absorb f (Channel.empty cv) (fmt.bytes msg)) c)
    (stage : outer.Stage) {b k : ℕ} (height : stage.log_n.val = b)
    (count : stage.queries.val = k) (bits : stage.query_bits = 18#u32)
    (small : b < 32) (fit : k ≤ 2^b)
    {v : alloc.vec.Vec Usize} {next : WireReader} {after : Live}
    (run : outer.exchange.read_and_verify_positions (Framing.keyOracle f) r c stage =
      ok (.Ok v,next,after)) (len : v.val.length = k) :
    ∃ u d, ∃ pos : Fin k ↪ Fin (2^b), Aligned origin next u ∧
      v.val = List.ofFn (fun i => Positions.index small (pos i)) ∧
      Framing.Stored (Channel.empty d) after.channel ∧
      ∀ {X : Type} (go : Security.Digest → WireIn → (Fin k ↪ Fin (2^b)) → Game (Option X))
        l, Sampling.Consistent f l →
        let offer := w.nonce (2^32)
        Drift.Table.play f (Raw.program (Flow.Query.game fmt (by omega : b ≤ 64)
          (fun y => Flow.ordered k (go y ((offer.map Prod.snd).getD w)))
          k cv msg (offer.map Prod.fst))) (Channel.log f l prior) =
        Drift.Table.play f (Raw.program (go d u pos)) (Channel.log f l after.oracle) := by
  subst b k
  let state := Channel.absorb f (Channel.empty cv) (fmt.bytes msg)
  let full := {state with calls := c.oracle}
  have stored : Framing.Stored full c.channel :=
    ⟨tracked.1.bound,tracked.1.cv,tracked.1.len,tracked.1.data⟩
  obtain ⟨i,u,d,p,nonce,move,wire,kept,play⟩ :=
    positions aligned f stored stage bits small fit run
  have size : p.card = stage.queries.val := by
    rw [← wire,Positions.wire,Finset.length_sort,Finset.card_map] at len
    exact len
  refine ⟨u,d,(p.orderEmbOfFin size).toEmbedding,move,
    wire.symm.trans (Positions.enumeration small p size),
    ⟨kept.bound,kept.cv,kept.len,kept.data⟩,?_⟩
  intro X go l ok offer
  unfold offer
  rw [nonce]
  simp only [Option.map_some,Option.getD_some,Flow.Query.game]
  erw [Channel.receive_eq f _ (Channel.empty cv) _ (Channel.consistent f ok prior)]
  specialize play l ok
  have eq : Channel.log f l full.calls = Channel.log f (Channel.log f l prior) state.calls := by
    change Channel.log f l c.oracle = _
    rw [tracked.2,Channel.log,List.foldl_append]
    rfl
  rw [eq] at play
  rw [Front.chain_play]
  erw [play]
  dsimp only [Flow.Query.proceed]
  rw [Flow.ordered,dite_eq_left size]

end Wire
end Ironwood.Verifier.Rust
