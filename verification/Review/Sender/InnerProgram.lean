import Review.Sender.InnerOrder
import Review.Sender.AttemptWitness

/-! Honest inner messages in draw order. The prover evaluates each
message at the real pad. For the oracle key, the same ciphertext is
interpreted at every possible pad, just as in the verifier. -/
noncomputable section
namespace Review.InnerSender
open Drift Ironwood Boundary Inner InnerCheck Composition Check
open scoped Classical BigOperators
set_option synthInstance.maxSize 5000
set_option maxRecDepth 5000
set_option maxHeartbeats 350000

abbrev Bits := Binary.Bits (N*128)

structure Rounds (n : ℕ) where
  clear : Msg n
  ids : Fin n → Nonce
  last : Pads → State 0
  coins : ℕ → Choice

structure Switches (n : ℕ) where
  clear : Messages GF128 n
  ids : Fin n → Nonce
  coins : ℕ → GF128

variable (I : Circuit) (bits : Bits) (p : Pads)

def skipMessage (h : High GF128 10 4) : LaneSkip.Message GF128 :=
  let g := LaneSkip.actual skipNodes (Ironwood.BinaryR1CS.gates I (fun _ => bits)) ((),packetPoint h) bits
  fun i => g.eval (skipNodes (.inr i))

def pair {n : ℕ} (x : State (n+1)) :=
  let g := Sumcheck.actual (Ironwood.BinaryR1CS.source I (fun _ => bits) skipNodes) x bits
  (g.coeff 1,g.coeff 2)

def values (x : State 0) :=
  let v := Ironwood.BinaryR1CS.values I skipNodes x bits
  (v.a default,v.b default)

/-- Only the current message is in the trial key. The rest of each
pad is passed to the following rounds. -/
def head {A : Type} [Add A] {n : ℕ} (a : A) (mask : Pads → Messages A (n+1)) (w : Pads) :
    Messages A (n+1) := (a + (mask p).1 + (mask w).1,(mask w).2)

def rounds : (n : ℕ) → (Fin n → Fin 31) → (x : Pads → State n) → (Pads → Msg n) →
    (∀ w, (x w).y = (x zeroPads).y) → Check Draw (Rounds n)
  | 0,_,x,_,_ => pure ⟨(),Fin.elim0,x,fun _ y =>
      ⟨y,by rw [SC.eq_bit,add_assoc,CharTwo.add_self_eq_zero,add_zero]; exact one_ne_zero⟩⟩
  | n+1,slot,x,mask,same => do
    let a := pair I bits (x p)
    let m := head p a mask
    let (nonce,r) ← seek (step x m same) (slot 0)
    let tail ← rounds n (Fin.tail slot) (advance x m (extend r)) (fun w => (mask w).2)
      (fun w => congrArg Fin.tail (same w))
    pure ⟨(a,tail.clear),Fin.cons nonce tail.ids,tail.last,
      fun i => if i = n then extend r else tail.coins i⟩

def switches (packed : Packed) : (n : ℕ) → (Fin n → Fin 31) →
    (Pads → FState n) → (Pads → Messages GF128 n) → Check Draw (Switches n)
  | 0,_,_,_ => pure ⟨(),Fin.elim0,fun _ => 0⟩
  | n+1,slot,x,mask => do
    let a := Frobenius.upper (x p) packed
    let m := head p a mask
    let (nonce,r) ← seek (frob x m) (slot 0)
    let tail ← switches packed n (Fin.tail slot) (update x m r) (fun w => (mask w).2)
    pure ⟨(a,tail.clear),Fin.cons nonce tail.ids,fun i => if i = n then r else tail.coins i⟩

def scSlot (i : Fin 21) : Fin 31 := ⟨2 + i.val,by omega⟩
def switchSlot (i : Fin 7) : Fin 31 := ⟨24 + i.val,by omega⟩

def labels (a b : Nonce) (sc : Fin 21 → Nonce) (c : Nonce) (sw : Fin 7 → Nonce) :
    Vector Label 31 :=
  let ids : Fin 31 → Nonce := Fin.cons a (Fin.cons b (Fin.append sc (Fin.cons c sw)))
  Vector.ofFn fun i => ([],UInt64.ofNat (ids i).val)

def send : Attempt.InnerProgram := do
  let (i,h) ← seek packet 0
  let s := skipMessage I bits h
  let start := {zeroPads with skip := s}
  let (j,z) ← seek (skip h (start.unmask p)) 1
  let x := fun w => startSum h z ((start.unmask p).unmask w)
  let sc ← rounds I bits p 21 scSlot x Scalars.rounds (fun _ => start_point h z _ _)
  let ab := values I bits (sc.last p)
  let mid := {start with rounds := sc.clear, a := ab.1, b := ab.2}
  let (k,r) ← seek (mix sc.last (mid.unmask p)) 23
  let y := fun w => startSwitch I (sc.last w) ((mid.unmask p).unmask w) r
  let sw ← switches p (Frobenius.pack gf128TraceBasis bits) 7 switchSlot y Scalars.frob
  let m : InnerProof := ⟨({mid with frob := sw.clear} : Pads).unmask p,labels i j sc.ids k sw.ids⟩
  let tape : InnerTape := ⟨h,z,sc.coins,r,sw.coins,m.label 30⟩
  pure (m,tape.plan I m.cipher)

private theorem scOrder (n : ℕ) (slot : Fin n → Fin 31) (x : Pads → State n) (mask : Pads → Msg n)
    (same : ∀ w, (x w).y = (x zeroPads).y)
    (i : ℕ) (seq : ∀ j, (slot j).val = i + j.val) :
    Runs i (i+n) (rounds I bits p n slot x mask same) := by
  induction n generalizing i with
  | zero => rw [rounds]; exact .done _ _
  | succ n ih =>
    rw [rounds]
    have eq : i = (slot 0).val := (seq 0).symm
    rw [eq]
    apply Runs.step
    rintro ⟨j,r⟩
    apply Runs.bind (ih _ _ _ _ _ (fun j => by rw [Fin.tail,seq,seq]; simp; omega))
    intro tail
    rw [show (slot 0).val+1+n = (slot 0).val+(n+1) by omega]
    exact .done _ _

private theorem switchOrder (packed : Packed) (n : ℕ) (slot : Fin n → Fin 31)
    (x : Pads → FState n) (mask : Pads → Messages GF128 n)
    (i : ℕ) (seq : ∀ j, (slot j).val = i + j.val) :
    Runs i (i+n) (switches p packed n slot x mask) := by
  induction n generalizing i with
  | zero => rw [switches]; exact .done _ _
  | succ n ih =>
    rw [switches]
    have eq : i = (slot 0).val := (seq 0).symm
    rw [eq]
    apply Runs.step
    rintro ⟨j,r⟩
    apply Runs.bind (ih _ _ _ _ (fun j => by rw [Fin.tail,seq,seq]; simp; omega))
    intro tail
    rw [show (slot 0).val+1+n = (slot 0).val+(n+1) by omega]
    exact .done _ _

attribute [local irreducible] seek rounds switches

theorem order : Runs 0 31 (send I bits p) := by
  unfold send
  refine Runs.step packet 0 ?_
  rintro ⟨i,h⟩
  refine Runs.step _ 1 ?_
  rintro ⟨j,z⟩
  apply Runs.bind (scOrder I bits p 21 scSlot _ _ _ 2 (fun _ => rfl))
  intro sc
  refine Runs.step _ 23 ?_
  rintro ⟨k,r⟩
  apply Runs.bind (switchOrder p _ 7 switchSlot _ _ 24 (fun _ => rfl))
  intro sw
  exact .done _ _

end Review.InnerSender
