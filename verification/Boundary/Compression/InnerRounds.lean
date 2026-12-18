import Boundary.Compression.InnerRun

/-! A trace of the 21 sumcheck and seven Frobenius draws. The round
indices count down just as in the two recursive Drift reductions. -/
noncomputable section
namespace Ironwood.Boundary.Simulator
open Drift Ironwood.Inner Ironwood.Composition Ironwood.Privacy FieldStream
open scoped Classical
set_option maxHeartbeats 1500000
set_option maxRecDepth 6000
set_option synthInstance.maxSize 5000

namespace Sequence
variable (t : InnerTape) (h : Online.Log) (s : Online.Stamp) (p : Online.EntryPin)
    (blocks : ℕ → Block)

def names (blocks : ℕ → Block) : ℕ → List Attempts.Label
  | 0 => []
  | n+1 => label (blocks n) :: names blocks n

@[simp] theorem names_length (n : ℕ) : (names blocks n).length = n := by
  induction n <;> simp_all [names]

abbrev State := InnerTape.State
abbrev Msg := SC.Coins GF128
abbrev FState := Frobenius.State Unit GF128 N

def advance {n : ℕ} (x : Pads → State (n+1)) (m : Pads → Msg (n+1)) (w : Pads) : State n :=
  Sumcheck.advance (x w,(m w).1) (t.step n ((x w).y 0))

def sc : (n : ℕ) → (Pads → State n) → (Pads → Msg n) → Prop
  | 0,_,_ => True
  | n+1,x,m =>
    Receipt t h s p (blocks n) (fun w => .step n (x w,(m w).1)) ∧
    sc n (advance t x m) (fun w => (m w).2)

def update {n : ℕ} (x : Pads → FState (n+1)) (m : Pads → Messages GF128 (n+1))
    (w : Pads) : FState n :=
  Frobenius.advance (x w) (m w).1 (t.frob n)

def frob : (n : ℕ) → (Pads → FState n) → (Pads → Messages GF128 n) → Prop
  | 0,_,_ => True
  | n+1,x,m =>
    Receipt t h s p (blocks n) (fun w => .frob n (x w) (m w).1) ∧
    frob n (update t x m) (fun w => (m w).2)

variable {t h s p blocks} (I : Circuit)

abbrev src := Ironwood.BinaryR1CS.source I InnerTape.fixed gf128Grid.nodes
abbrev steps (n : ℕ) := Sumcheck.rounds (src I) InnerTape.replies n
abbrev switch (n : ℕ) := Frobenius.rounds gf128TraceBasis InnerTape.fixed
  (Ironwood.BinaryR1CS.publicHolds I) InnerTape.switchOracle n

theorem steps_follow (n : ℕ) (x : Pads → State n) (m : Pads → Msg n)
    (r : sc t h s p blocks n x m) :
    Follows t h s p (fun w => (steps I n).reduce (x w) (m w)) (names blocks n) := by
  induction n with
  | zero => exact Follows.done x
  | succ n ih =>
    rw [sc] at r
    have start := r.1.follows (fun w y => Sumcheck.advance (x w,(m w).1) y)
    exact start.bind (fun w v => (steps I n).reduce v (m w).2)
      (ih (advance t x m) (fun w => (m w).2) r.2)

theorem switch_follow (n : ℕ) (x : Pads → FState n) (m : Pads → Messages GF128 n)
    (r : frob t h s p blocks n x m) :
    Follows t h s p (fun w => (switch I n).reduce (x w) (m w)) (names blocks n) := by
  induction n with
  | zero => exact Follows.done x
  | succ n ih =>
    rw [frob] at r
    have start := r.1.follows (fun w y => Frobenius.advance (x w) (m w).1 y)
    exact start.bind (fun w v => (switch I n).reduce v (m w).2)
      (ih (update t x m) (fun w => (m w).2) r.2)

end Sequence
end Ironwood.Boundary.Simulator
