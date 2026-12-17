import Boundary.Compression.Pass

/-! Interpret the two descending loops. Unmasking is pointwise. The
public tap of the state is also used to assemble the response plan. -/
noncomputable section
namespace Ironwood.Boundary.Simulator.Flow
open DriftLab Security FieldStream Ironwood.Composition Ironwood.Inner Ironwood.Privacy
open Sequence (State Msg FState)
open scoped Classical
set_option maxHeartbeats 950000
set_option maxRecDepth 5500
set_option synthInstance.maxSize 5500

def scalar (b : Block) : GF128 := Verifier.Recovery.value b.2.1.1
def pair (b : Block) := (scalar b,Verifier.Recovery.value b.2.1.2)
def tail (f : Channel.Table) (b : ℕ → Block) : ℕ → Digest → Digest
  | 0,cv => cv
  | n+1,_ => tail f b n (Bridge.resume f (b n))

variable (s : Online.Stamp) (p : Online.EntryPin)

def switch : (n : ℕ) → (Pads → FState n) → (Pads → Messages GF128 n) →
    (Messages GF128 n → Messages GF128 n → Flow) → Flow
  | 0,_,_,k => k () ()
  | n+1,x,pad,k =>
    trial (stage := .frob n) s p (by simp)
      (fun b w => .frob n (x w) (scalar b + (pad w).1)) fun b y =>
    switch n (fun w => Frobenius.advance (x w) (scalar b + (pad w).1) y)
      (fun w => (pad w).2) fun m rs => k (scalar b,m) (y,rs)

def stepKey {n : ℕ} (x : Pads → State (n+1)) (pad : Pads → Msg (n+1)) (b : Block)
    (w : Pads) : Round (.step n) :=
  .step n (x w,((pair b).1+(pad w).1.1,(pair b).2+(pad w).1.2))

def steps : (n : ℕ) → (Pads → State n) → (Pads → Msg n) →
    ((Pads → State 0) → Msg n → Msg n → Flow) → Flow
  | 0,x,_,k => k x () ()
  | n+1,x,pad,k =>
    if same : ∀ w, (x w).y = (x zeroPads).y then
      trial s p (by simp) (stepKey x pad) fun b y =>
      steps n (fun w => Sumcheck.advance
        (x w,((pair b).1+(pad w).1.1,(pair b).2+(pad w).1.2))
        ⟨y.val,by rw [same w]; exact y.property⟩)
        (fun w => (pad w).2) fun final m rs => k final (pair b,m) (((x zeroPads).y 0,y.val),rs)
    else stop

variable (g : Context) (t : InnerTape) (bs : ℕ → Block)

def SwitchReads : (n : ℕ) → Digest → Messages GF128 n → Prop
  | 0,_,_ => True
  | n+1,cv,m =>
    (bs n).1 = cv ∧ scalar (bs n) = m.1 ∧
    Accepted g (bs n) (.frob n) (fun _ => t.frob n) ∧
    SwitchReads n (Bridge.resume g.table (bs n)) m.2

def StepReads : (n : ℕ) → Digest → Msg n → (Fin n → GF128) → Prop
  | 0,_,_,_ => True
  | n+1,cv,m,y =>
    (bs n).1 = cv ∧ pair (bs n) = m.1 ∧
    Accepted g (bs n) (.step n) (fun _ => (t.step n (y 0)).val) ∧
    StepReads n (Bridge.resume g.table (bs n)) m.2 (Fin.tail y)

end Ironwood.Boundary.Simulator.Flow
