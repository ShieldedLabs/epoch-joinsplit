import Rust.Observe
import Rust.Statement

noncomputable section
namespace Ironwood.Verifier.Rust.Framing
open Aeneas Aeneas.Std Result ControlFlow WP
open epoch_joinsplit.transcript
open Ironwood.Boundary Ironwood.Boundary.Channel
set_option maxHeartbeats 800000
set_option maxRecDepth 5000

theorem started (f : Table) (d : Aeneas.Std.Array U8 32#usize)
    (w : Statement.Words) (x : Security.Public)
    (hw : Statement.limbs w = Entry.words x) :
    let s := absorb f (empty (seed (bytes d.val))) (Entry.publicBytes (Entry.words x))
    channel.ChainedChannel.from_public (keyOracle f) d 26#usize w.to_slice [] ⦃ p =>
      ∃ c, Stored s c ∧ p = (some c,s.calls) ⦄ := by
  intro s
  have n : w.to_slice.val.length = 26 := by simp
  have first : w.to_slice.val[0] = 1#u64 := by
    have eq := congrArg (fun l => l[0]?) hw
    simp only [Statement.limbs,Entry.words,List.getElem?_map,List.getElem?_ofFn,
      dite_eq_left (by decide : 0 < 26),List.getElem?_eq_getElem (by scalar_tac : 0 < w.val.length),
      Option.map_some,Option.some.injEq] at eq
    apply UScalar.eq_of_val_eq
    have one := congrArg UInt64.toNat eq
    simp [R1CS.Circuit.JoinSplit.Public.pack] at one
    simp only [Array.val_to_slice]
    exact one.trans (by decide : (1 : UInt64).toNat = (1#u64).val)
  unfold channel.ChainedChannel.from_public
  simp only [show w.to_slice.len = 26#usize by apply UScalar.eq_of_val_eq; exact n,
    bne_self_eq_false,Bool.false_eq_true,ite_false,core.slice.Slice.is_empty]
  step*
  apply WP.spec_bind (init d)
  intro c stored
  apply WP.spec_bind (public_loop f stored w.to_slice)
  rintro ⟨log,ch⟩ ⟨rep,calls⟩
  dsimp only at rep calls
  have wire : publicData w.to_slice.val = Entry.publicBytes (Entry.words x) := by
    rw [← hw,Array.val_to_slice,Entry.publicBytes,Statement.limbs,List.flatMap_map]
    rfl
  rw [wire] at rep calls
  exact (WP.spec_ok _).mpr ⟨ch,rep,congrArg (fun l => (some ch,l)) calls⟩

end Ironwood.Verifier.Rust.Framing
