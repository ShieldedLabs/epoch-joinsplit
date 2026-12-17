import Boundary.Compression.Loops

/-! The selector reads the actual ciphertext from the compression
inputs. The recursion also reconstructs the message and coin vectors
needed by the following request, in forward order. -/
noncomputable section
namespace Ironwood.Boundary.Simulator.Flow
open DriftLab Security FieldStream Ironwood.Composition Ironwood.Inner Ironwood.Privacy
open Sequence (State Msg FState)
open scoped Classical
set_option maxHeartbeats 1200000
set_option maxRecDepth 5500
set_option synthInstance.maxSize 5500

variable {g : Context} {t : InnerTape} {bs : ℕ → Block}
  {n : ℕ} {cv : Digest}

theorem SwitchReads.live {msg : Messages GF128 n}
    (reads : SwitchReads g t bs n cv msg) (x : Pads → FState n) (pad : Pads → Messages GF128 n)
    (k : Messages GF128 n → Messages GF128 n → Flow)
    (pos : Live g cv (switch g.stamp g.pin n x pad k)) :
    Sequence.frob t g.ideal g.stamp g.pin bs n x (fun w => combine n msg (pad w)) ∧
    Live g (tail g.table bs n cv) (k msg (t.rho n)) := by
  induction n generalizing cv with
  | zero => exact ⟨trivial,pos⟩
  | succ n ih =>
    rw [SwitchReads] at reads
    obtain ⟨rfl,field,ok,rest⟩ := reads
    obtain ⟨v,msg⟩ := msg
    change scalar (bs n) = v at field
    subst v
    rw [switch] at pos
    have pass := ok.frob (t := t) x (fun w => scalar (bs n) + (pad w).1)
    obtain ⟨receipt,after⟩ := pos.trial ok.log pass
    have sub := ih rest (fun w => Frobenius.advance (x w) (scalar (bs n) + (pad w).1) (t.frob n))
      (fun w => (pad w).2) (fun m rs => k (scalar (bs n),m) (t.frob n,rs)) after
    exact ⟨⟨receipt,sub.1⟩,sub.2⟩

theorem StepReads.live (I : Circuit) {msg : Msg n} {y : Fin n → GF128}
    (reads : StepReads g t bs n cv msg y) (x : Pads → State n) (pad : Pads → Msg n)
    (same : ∀ w, (x w).y = y)
    (k : (Pads → State 0) → Msg n → Msg n → Flow)
    (pos : Live g cv (steps g.stamp g.pin n x pad k)) :
    let m := fun w => combinePairs n msg (pad w)
    Sequence.sc t g.ideal g.stamp g.pin bs n x m ∧
    Live g (tail g.table bs n cv) (k (fun w => t.last I n (x w) (m w)) msg
      (t.sc n (x zeroPads) (m zeroPads))) := by
  induction n generalizing cv with
  | zero => exact ⟨trivial,pos⟩
  | succ n ih =>
    rw [StepReads] at reads
    obtain ⟨rfl,field,ok,rest⟩ := reads
    obtain ⟨v,msg⟩ := msg
    change pair (bs n) = v at field
    subst v
    have fixed : ∀ w, (x w).y = (x zeroPads).y := fun w => (same w).trans (same zeroPads).symm
    rw [steps,dite_eq_left fixed] at pos
    let m := fun w => combinePairs (n+1) (pair (bs n),msg) (pad w)
    have pass : Pass t g.table (bs n) (stepKey x pad (bs n)) :=
      ok.step (t := t) (fun w => (x w,(m w).1)) (fun w => congrFun (same w) 0)
    obtain ⟨receipt,after⟩ := pos.trial ok.log pass
    let next := Sequence.advance t x m
    have eq (w) : (next w).y = Fin.tail y := congrArg Fin.tail (same w)
    let coin := t.step n ((x zeroPads).y 0)
    have new : next = fun w => Sumcheck.advance (x w,(m w).1)
        ⟨coin.val,by change Sumcheck.eqWeight ((x w).y 0) coin.val ≠ 0
                     rw [fixed w]; exact coin.property⟩ := by
      funext w
      unfold next Sequence.advance
      apply congrArg (Sumcheck.advance _)
      apply Subtype.ext
      exact congrArg (fun pt => (t.step n (pt 0)).val) (fixed w)
    have sub := ih rest next (fun w => (pad w).2) eq
      (fun final msgs rs => k final (pair (bs n),msgs) (((x zeroPads).y 0,coin.val),rs))
      (by rw [new]; exact after)
    exact ⟨⟨receipt,sub.1⟩,sub.2⟩

end Ironwood.Boundary.Simulator.Flow
