import Boundary.Circuit
import Review.Cost
import Boundary.VerifyInner

/-! Compute the public linear functional in one pass. The verifier
keeps a state for each possible pad interpretation of an oracle key.
Every interpretation sees the same challenge. Only its zero-pad state
is needed for the coefficients sent to the bridge. -/
noncomputable section
namespace Review
open Ironwood Ironwood.Inner Ironwood.Composition Boundary InnerCheck Drift

/-- The inner verifier addresses an equation by its lane and the bits of
its packet or copy port. Only the public prefix depends on the statement. -/
abbrev Matrix (addressBits : Nat) := Fin 64 → Binary.Bits addressBits → List (Fin (N * 128))

structure Key where
  (a b c : Matrix 21)
  copy : Matrix 17

def key {C : Ironwood.R1CS.ChipCircuit} (d : Dimensions C) : Key where
  a lane packet := flatten (C.toInstance.a (packets d packet) lane)
  b lane packet := flatten (C.toInstance.b (packets d packet) lane)
  c lane packet := flatten (C.toInstance.c (packets d packet) lane)
  copy lane port := flatten (C.toInstance.copy (ports d port) lane)

/-- Evaluate one matrix column. Interpolate its 64 lanes at the skip
challenge, then fold at the sumcheck challenges. The copy matrix uses
the first 17 coordinates of the original packet point. -/
def transpose (k : Key) (x : State 0) (r : Ironwood.BinaryR1CS.Mix F) : Fin (N*128) → F :=
  let lane v := (LaneSkip.extend skipNodes v).eval x.handle.2
  -- Bit j contributes once if it occurs an odd number of times.
  let column j (l : List (Fin (N*128))) : F := if l.count j % 2 = 1 then 1 else 0
  -- Interpolate over the 64 lanes, then follow the sumcheck path.
  let gate (M : Matrix 21) j :=
    x.path.apply (fun b => lane (fun i => column j (M i b))) default
  -- The copy constraint uses only the first 17 coordinates of the packet point.
  let y := ((Fin.appendEquiv 17 4).symm x.handle.1.2).1
  let copy j := lane fun i => ∑ b, Binary.basis y b * column j (k.copy i b)
  fun j => gate k.a j + r 0 * gate k.b j + r 1 * (x.scale * gate k.c j) + r 2 * copy j

/-- Convert a bit equation into the 128 conjugate equations. Each word
has 128 consecutive bits, paired against the trace-dual basis. -/
def start (k : Key) (x : State 0) (m : Pads) (r : Ironwood.BinaryR1CS.Mix F) : FState 7 where
  handle := ()
  -- For conjugate i, combine the 128 bit coefficients j of word u.
  q i u := ∑ j, traceDual j * (Frobenius.phi i.val).symm (transpose k x r (finProdFinEquiv (u,j)))
  -- Only the first equation carries the original target.
  c i := if i.val = 0 then Ironwood.BinaryR1CS.rhs x (m.a,m.b) r else 0

/-- Return the final states and the coordinate/challenge pairs in draw order. -/
def rounds : (n : ℕ) → (Fin n → Label) →
    (x : Pads → State n) → (Pads → Msg n) → (∀ w, (x w).y = (x zeroPads).y) →
    Check Draw ((Pads → State 0) × Msg n)
  | 0,_,x,_,_ => pure (x,())
  | n+1,label,x,m,h => do
    -- One challenge r is shared by every interpretation w of the masked transcript.
    let r : Step ((x zeroPads).y 0) ← draw (label 0) (fun w => .step n (x w) (m w).1)
      (fun w => by simp only [Question.shape,h w])
    -- Advance by one coordinate. The remaining n coordinates go to the recursive call.
    let next w := Sumcheck.advance (x w,(m w).1) ⟨r.val,by rw [h w]; exact r.property⟩
    let (last,rest) ← rounds n (Fin.tail label) next (fun w => (m w).2)
      (fun w => congrArg Fin.tail (h w))
    pure (last,(((x zeroPads).y 0,r.val),rest))

def switches : (n : ℕ) → (Fin n → Label) →
    (Pads → FState n) → (Pads → Messages F n) → Check Draw ((Pads → FState 0) × Messages F n)
  | 0,_,x,_ => pure (x,())
  | n+1,label,x,m => do
    let r : F ← draw (label 0) (fun w => .frob n (x w) (m w).1) (fun _ => rfl)
    -- One challenge combines each pair of conjugate equations into one.
    let next := fun w => Frobenius.advance (x w) (m w).1 r
    let (last,tail) ← switches n (Fin.tail label) next (fun w => (m w).2)
    pure (last,r,tail)

/-- The final switched functional already contains the coefficients
and the right hand side under each interpretation. -/
structure Result where
  plan : Plan
  -- The coefficients are public. The target still depends on the pads.
  target : Pads → F
  scale : F

def inner (k : Key) (m : InnerProof) : Check Draw Result := do
  -- clear w is what the proof would say if w were the pad.
  let clear := m.cipher.unmask
  let high : High F 10 4 ← draw (m.label 0) (fun _ => .packet) (fun _ => rfl)
  -- z is an interpolation point outside the 64 original lanes.
  let z : Skip ← draw (m.label 1) (fun w => .skip (packetPoint high) (clear w).skip) (fun _ => rfl)
  let (last,coins) ← rounds 21 m.scLabel
    (fun w => startSum high z (clear w)) (fun w => (clear w).rounds)
    (fun w => start_point high z (clear w) (clear zeroPads))
  -- Mix the three gate forms and the copy constraint after the last sumcheck message.
  let r : Ironwood.BinaryR1CS.Mix F ← draw (m.label 23) (fun w => .mix (last w) ((clear w).a,(clear w).b)) (fun _ => rfl)
  -- Seven halvings reduce 128 equations to one. rho records the challenges.
  let (out,rho) ← switches 7 m.switchLabel
    (fun w => start k (last w) (clear w) r) (fun w => (clear w).frob)
  -- Use zero pads to read the shared coefficients. Keep the target for every pad.
  let plan := Plan.mk ((out zeroPads).q (0 : Fin 1)) ⟨z.val,coins,r,rho⟩ m.cipher (m.label 30)
  pure ⟨plan,fun w => (out w).c (0 : Fin 1),r 1 * (last zeroPads).scale⟩

end Review
