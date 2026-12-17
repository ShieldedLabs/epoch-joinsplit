import Rust.Resume

/-! After root comparison, Rust absorbs exactly the sibling prefix that
was read. Each digest goes through the same channel as the public words. -/
noncomputable section
namespace Ironwood.Verifier.Rust.OuterMerkle
open Aeneas Aeneas.Std Result WP
open epoch_joinsplit epoch_joinsplit.transcript
open Ironwood.Boundary Simulator Simulator.Flow
open EntryCodec (Live)
set_option maxHeartbeats 800000
set_option maxRecDepth 6000

theorem siblings_eq (f : Channel.Table) {s : Channel.State} {c : Live}
    (tracked : First.Tracks s c) (ss : Slice Wire.Digest) :
    OracleChannel.observe_digests (Framing.keyOracle f) c ss ⦃ out =>
      First.Tracks (Channel.absorb f s ((ss.val.map toDigest).flatMap Entry.rootBytes)) out ⦄ := by
  unfold OracleChannel.observe_digests OracleChannel.observe_digests_loop
  apply loop.spec_decr_nat (fun p => ss.val.length - p.2.val)
    (fun p => p.2.val ≤ ss.val.length ∧ First.Tracks
      (Channel.absorb f s (((ss.val.take p.2.val).map toDigest).flatMap Entry.rootBytes)) p.1)
  · rintro ⟨channel,i⟩ ⟨le,inv⟩
    dsimp only at le inv
    simp only [OracleChannel.observe_digests_loop.body]
    split
    · rename_i lt
      have bound : i.val < ss.val.length := lt
      step as ⟨d,hd⟩
      apply spec_bind (First.root f inv d)
      intro after stored
      step as ⟨j,inc⟩
      refine ⟨by omega,?_,by omega⟩
      rw [inc,List.take_succ_eq_append_getElem bound,List.map_append,List.flatMap_append,
        Channel.append]
      simpa only [List.map_singleton,List.flatMap_singleton,rootBytes_toDigest,hd] using stored
    · rename_i ge
      have eq : i.val = ss.val.length := le_antisymm le (le_of_not_gt ge)
      simpa [eq] using inv
  · simpa [Channel.absorb] using tracked

end Ironwood.Verifier.Rust.OuterMerkle
