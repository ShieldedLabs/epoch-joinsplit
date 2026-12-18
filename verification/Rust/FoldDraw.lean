import Rust.OuterDraw
import Rust.History

/-! A bounded fold squeeze gives one scalar followed by the fresh
weights. The final round has no weights. Its fresh answers pass to
the next stage or to terminal reconstruction. -/
noncomputable section
namespace Ironwood.Verifier.Rust.Wire
variable {origin : ByteArray}
open Aeneas Aeneas.Std Result
open epoch_joinsplit epoch_joinsplit.field.gf128
open Ironwood.Boundary Simulator Simulator.Flow
open EntryCodec (Live)
open Ironwood.Security (Key Digest Game)
open Drift Folding
set_option maxHeartbeats 1100000
set_option maxRecDepth 6200

def coefficients {s : Shape} {n : ℕ} (c : Coins F128 s n) : List F128 :=
  List.ofFn ((Split.foldFields s n).symm c.2)

theorem final_coefficients {s : Shape} (c : Coins F128 s 0) :
    coefficients c = [c.2.1] := by
  rfl

theorem next_coefficients {s : Shape} {n : ℕ} (c : Coins F128 s (n+1)) :
    coefficients c = c.2.1 :: List.ofFn c.2.2 := by
  change List.ofFn (Fin.cons c.2.1 c.2.2 : Fin (s.fresh (n+1)+1) → F128) = _
  rw [List.ofFn_succ]
  rfl

theorem foldDraw {r w} (aligned : Aligned origin r w) (f : Channel.Table)
    {prior : List Key} {c : Live} (cv : Security.Digest) (xs : Channel.Bytes)
    (tracked : Following prior (Channel.absorb f (Channel.empty cv) xs) c)
    (s : Shape) (n : ℕ) (bits : U32) (positive : 0 < s.workBits)
    (small : s.workBits + 7 < 64) (width : bits.val = s.workBits)
    (k : Usize) (size : k.val = Split.count s n)
    {v : Anchors.Values} {reader : codec.WireReader} {after : Live}
    (run : outer.exchange.read_fold_coins (First.methods f) r c bits k =
      ok (.Ok v,reader,after)) :
    ∃ i u d z, w.nonce (2^(s.workBits+7)) = some (i,u) ∧ Aligned origin reader u ∧
      v.val = coefficients (s := s) (n := n) z ∧
      Framing.Stored (Channel.empty d after.oracle) after.channel ∧
      ∀ {X : Type} (next : Security.Digest → Coins F128 s n → Game (Option X)) l,
        Sampling.Consistent f l →
        Drift.Table.play f (Raw.program (Squeeze.game (Split.fold s (by omega) n) s.workBits
          next cv xs (some (BitVec.ofNat 64 i.val)))) (Channel.log f l prior) =
        Drift.Table.play f (Raw.program (next d z)) (Channel.log f l after.oracle) := by
  have h := fold_coins aligned f (following_iff.mp tracked) bits width positive small k run
  rw [size] at h
  obtain ⟨i,u,d,z,nonce,move,fields,stored,play⟩ := h
  refine ⟨i,u,d,(z.1,Split.foldFields s n z.2),nonce,move,?_,stored,?_⟩
  · simp only [coefficients,Equiv.symm_apply_apply,fields]
  · intro X next l ok
    specialize play (fun a y => next a (y.1,Split.foldFields s n y.2)) l ok
    unfold Squeeze.game
    erw [Channel.receive_eq f _ (Channel.empty cv) xs (Channel.consistent f ok prior)]
    simp only [prepend,Channel.log,List.foldl_append] at play
    exact play

end Ironwood.Verifier.Rust.Wire
