import Rust.Absorption

/-! Exact nonce errors and the post-preparation state on both paths. -/
noncomputable section
namespace Ironwood.Verifier.Rust.Framing
open Aeneas Aeneas.Std Result ControlFlow WP epoch_joinsplit.transcript
open Ironwood.Boundary.Channel Ironwood.Verifier.Rust.Positions
set_option maxHeartbeats 1200000

def nonceError (n limit : U64) (bits : U32) : Option ChannelError :=
  if bits = 0#u32 then
    if n = 0#u64 then none else some .NonZeroNonceWithoutPow
  else if n ≥ limit then some .NonceOutOfBounds else none

theorem checked (f : Boundary.Channel.Table) {s : State} {c : ChainedChannel} (h : Stored s c)
    (n limit : U64) (bits : U32) :
    channel.ChainedChannel.checked_block (compress f) c n bits limit s.calls ⦃ p =>
      let t := prepare f s bits.val
      match p.1 with
      | .Err e => nonceError n limit bits = some e ∧ p.2 = (c,s.calls)
      | .Ok (cv,w) => nonceError n limit bits = none ∧ Tracks t p.2 ∧
          (digest cv,readBlock w) = block t bits.val n.bv ⦄ := by
  unfold channel.ChainedChannel.checked_block
  by_cases hz : bits = 0#u32
  · subst bits
    simp only [ite_true,ite_eq_right (by decide : ¬ 0#u32 > 0#u32),bne_iff_ne]
    split
    · rename_i bad
      exact (WP.spec_ok _).mpr ⟨by simp [nonceError,bad],rfl⟩
    · rename_i good
      apply WP.spec_bind (prepare_eq f h 0#u32)
      rintro ⟨⟨cv,w⟩,ch,cs⟩ ⟨tracks,eq,loaded⟩
      refine (WP.spec_ok _).mpr ⟨by simp [nonceError,not_not.mp good],tracks,?_⟩
      dsimp only at eq loaded
      rw [eq,read_loaded loaded]
      rfl
  · have pos : bits > 0#u32 := by scalar_tac
    have hp : bits.val > 0 := pos
    simp only [ite_eq_right hz,ite_eq_left pos]
    split
    · rename_i bad
      exact (WP.spec_ok _).mpr ⟨by simp [nonceError,hz,bad],rfl⟩
    · rename_i good
      apply WP.spec_bind (prepare_eq f h bits)
      rintro ⟨⟨cv,w⟩,ch,cs⟩ ⟨tracks,eq,loaded⟩
      dsimp only at eq loaded
      apply WP.spec_bind (read_tagged loaded n)
      intro msg tag
      refine (WP.spec_ok _).mpr ⟨by simp [nonceError,hz,good],tracks,?_⟩
      rw [eq,tag,block,ite_eq_left hp]

end Ironwood.Verifier.Rust.Framing
