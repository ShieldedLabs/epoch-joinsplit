import Review.Sender.InnerProgram

/-! Search the same nonce spaces using only a ciphertext. Every key is
computed for all interpretations of the ciphertext, as in verifyInner.
No witness, pad or preselected challenge is an input. -/
noncomputable section
namespace Review.InnerSender
open Drift Ironwood Boundary Inner InnerCheck Composition Check
open scoped Classical BigOperators
set_option synthInstance.maxSize 5000
set_option maxRecDepth 5000
set_option maxHeartbeats 350000

structure SumTrace (n : ℕ) where
  ids : Fin n → Nonce
  last : Pads → State 0
  coins : ℕ → Choice

structure SwitchTrace (n : ℕ) where
  ids : Fin n → Nonce
  coins : ℕ → GF128

def visible {A : Type} [Add A] {n : ℕ} (c : A) (mask : Pads → Messages A (n+1)) (w : Pads) :
    Messages A (n+1) := (c + (mask w).1,(mask w).2)

def publicRounds : (n : ℕ) → (Fin n → Fin 31) → (x : Pads → State n) → (Pads → Msg n) →
    (∀ w, (x w).y = (x zeroPads).y) → Msg n → Check Draw (SumTrace n)
  | 0,_,x,_,_,_ => pure ⟨Fin.elim0,x,fun _ y =>
      ⟨y,by rw [SC.eq_bit,add_assoc,CharTwo.add_self_eq_zero,add_zero]; exact one_ne_zero⟩⟩
  | n+1,slot,x,mask,same,c => do
    let m := visible c.1 mask
    let (nonce,r) ← seek (step x m same) (slot 0)
    let tail ← publicRounds n (Fin.tail slot) (advance x m (extend r)) (fun w => (mask w).2)
      (fun w => congrArg Fin.tail (same w)) c.2
    pure ⟨Fin.cons nonce tail.ids,tail.last,fun i => if i = n then extend r else tail.coins i⟩

def publicSwitches : (n : ℕ) → (Fin n → Fin 31) → (Pads → FState n) →
    (Pads → Messages GF128 n) → Messages GF128 n → Check Draw (SwitchTrace n)
  | 0,_,_,_,_ => pure ⟨Fin.elim0,fun _ => 0⟩
  | n+1,slot,x,mask,c => do
    let m := visible c.1 mask
    let (nonce,r) ← seek (frob x m) (slot 0)
    let tail ← publicSwitches n (Fin.tail slot) (update x m r) (fun w => (mask w).2) c.2
    pure ⟨Fin.cons nonce tail.ids,fun i => if i = n then r else tail.coins i⟩

def simulate (I : Circuit) (c : Pads) : Check Draw (InnerProof × InnerTape) := do
  let (i,h) ← seek packet 0
  let (j,z) ← seek (skip h c) 1
  let x := fun w => startSum h z (c.unmask w)
  let sc ← publicRounds 21 scSlot x Scalars.rounds (fun _ => start_point h z _ _) c.rounds
  let (k,r) ← seek (mix sc.last c) 23
  let y := fun w => startSwitch I (sc.last w) (c.unmask w) r
  let sw ← publicSwitches 7 switchSlot y Scalars.frob c.frob
  let m : InnerProof := ⟨c,labels i j sc.ids k sw.ids⟩
  pure (m,⟨h,z,sc.coins,r,sw.coins,m.label 30⟩)

end Review.InnerSender
