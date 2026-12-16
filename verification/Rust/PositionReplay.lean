import Rust.PositionTrial
import Boundary.PositionReplay

/-! Transport the partial-counter coupling through Rust's channel,
including its sorted machine-word representation of the opening slots. -/
noncomputable section
namespace Ironwood.Verifier.Rust.Framing
open Aeneas Aeneas.Std Result ControlFlow WP epoch_joinsplit.transcript
open Ironwood.Boundary Ironwood.Boundary.Channel Ironwood.Verifier.Rust.Positions
open Ironwood.Boundary.PositionSwap Ironwood.Outer.Link
open scoped Classical
set_option maxHeartbeats 1500000
set_option maxRecDepth 5000

theorem sorted_wire {b j : ℕ} (small : b < 32) (e : Fin j ↪ Candidate b) :
    wire small (Finset.univ.map e) =
      (List.finRange j).map (index small ∘ sorted e) := by
  rw [← List.map_map,wire_order]
  exact (Finset.map_sort (index small) (Finset.univ.map e) (· ≤ ·) (· ≤ ·) (fun _ _ _ _ => Iff.rfl)).symm

variable (f : Boundary.Channel.Table) (bits k : Usize) (enough : k.val ≤ 2^bits.val)

include enough in
theorem reserved {s : State} {c : ChainedChannel} (h : Stored s c)
    (incoming : Slice U8) (n : U64) (small : bits.val < 32)
    {l : DriftLab.Log Raw.O} (valid : Sampling.Consistent f l) :
    let hb : bits.val ≤ 64 := by omega
    letI : Nonempty (Fin k.val ↪ Candidate bits.val) := ⟨Fin.castLEEmb enough⟩
    let after := absorb f s (bytes incoming.val)
    let b := block (prepare f after 18) 18 n.bv
    let g := receive (positionGame hb k.val n.bv) s (bytes incoming.val)
    let played := Ironwood.Table.play f (Raw.program g) (log f l s.calls)
    run f bits k c incoming n s.calls ⦃ r =>
      log f l (calls r) = played.1 ∧ status f bits k after n small r ∧
      (calls r).length ≤ after.calls.length + 10 ∧
      ∀ (z : Reservation (Candidate bits.val) k.val) (t : Speculation.Tape),
        PositionSwap.observed hb f b z t →
        output r = if n.val ≥ 2^32 then none
          else if (Verifier.Positions.select k.val (candidates hb z.2.2)).card = k.val then
            if (reveal z).1 = 0 then
              some ((t (FieldStream.key b 0)).1,
                (List.finRange k.val).map (fun i => index small (sorted (reveal z).2 i)))
            else none
          else none ⦄ := by
  let _ : Nonempty (Fin k.val ↪ Candidate bits.val) := ⟨Fin.castLEEmb enough⟩
  dsimp only
  apply WP.spec_mono (game f bits k enough h incoming n small valid)
  rintro r ⟨view,agrees,cost⟩
  refine ⟨congrArg Prod.fst view,agrees,cost,?_⟩
  intro z t hit
  have out := congrArg Prod.snd view
  dsimp only at out
  rw [receive_eq f _ _ _ valid,position_eq f _ _ _ _ valid] at out
  rw [out,show n.bv.toNat = n.val by rfl]
  split
  · rfl
  dsimp only
  rw [(PositionSwap.replay _ hit).2,Query.ideal]
  split_ifs <;> simp only [Option.map_some,Option.map_none,sorted_wire,Function.comp_def]

end Ironwood.Verifier.Rust.Framing
