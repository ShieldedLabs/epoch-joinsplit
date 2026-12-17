import Boundary.InnerTrial

/-! The sumcheck and Frobenius verifiers issue one masked query per
round. Each state below is a function of the pads, never a supplied
witness. The sumcheck evaluation point is public at every round. -/
noncomputable section
namespace Ironwood.Boundary.RSM2.InnerCheck
open DriftLab Ironwood.Inner Ironwood.Composition Check
open scoped Classical
set_option maxHeartbeats 1600000
set_option maxRecDepth 6000

def names (label : ℕ → Label) : ℕ → List Label
  | 0 => []
  | n+1 => label n :: names label n

/-- The recorded challenge is only used at its actual public point. -/
def extend {y : GF128} (r : Step y) : Choice :=
  fun z => if h : y = z then h ▸ r else ⟨z,by
    rw [SC.eq_bit,add_assoc,CharTwo.add_self_eq_zero,add_zero]; exact one_ne_zero⟩

def advance {n : ℕ} (x : Pads → State (n+1)) (m : Pads → Msg (n+1))
    (r : Choice) (w : Pads) : State n :=
  Sumcheck.advance (x w,(m w).1) (r ((x w).y 0))

def sumcheck (label : ℕ → Label) : (n : ℕ) →
    (x : Pads → State n) → (Pads → Msg n) → (∀ w, (x w).y = (x zeroPads).y) →
    Check Draw ((Pads → State 0) × (ℕ → Choice))
  | 0,x,_,_ => pure (x,fun _ y => ⟨y,by
      rw [SC.eq_bit,add_assoc,CharTwo.add_self_eq_zero,add_zero]; exact one_ne_zero⟩)
  | n+1,x,m,h => do
    let r ← (step x m h).draw (label n)
    let next := advance x m (extend r)
    let tail ← sumcheck label n next (fun w => (m w).2)
      (fun w => congrArg Fin.tail (h w))
    pure (tail.1,fun i => if i = n then extend r else tail.2 i)

def update {n : ℕ} (x : Pads → FState (n+1)) (m : Pads → Messages GF128 (n+1))
    (r : GF128) (w : Pads) : FState n := Frobenius.advance (x w) (m w).1 r

def switch (label : ℕ → Label) : (n : ℕ) →
    (Pads → FState n) → (Pads → Messages GF128 n) → Check Draw (ℕ → GF128)
  | 0,_,_ => pure (fun _ => 0)
  | n+1,x,m => do
    let r ← (frob x m).draw (label n)
    let tail ← switch label n (update x m r) (fun w => (m w).2)
    pure (fun i => if i = n then r else tail i)

section Proofs
variable (I : Circuit) (t : InnerTape) {l : History} {label : ℕ → Label}

abbrev steps (n : ℕ) := Sumcheck.rounds (InnerTape.src I) InnerTape.replies n
abbrev switches (n : ℕ) := Frobenius.rounds gf128TraceBasis InnerTape.fixed
  (R1CS.publicHolds I) InnerTape.switchOracle n

private theorem cast_step {y z : GF128} (e : y = z) (r : Step y) :
    cast (congrArg Step e) r = extend r z := by
  subst z
  simp [extend]

theorem sumcheck_ok (n : ℕ) (x : Pads → State n) (m : Pads → Msg n)
    (h : ∀ w, (x w).y = (x zeroPads).y) {result}
    (ok : Pass l (sumcheck label n x m h) result)
    (agree : ∀ i < n, t.step i = result.2 i) :
    Follows t l (fun w => (steps I n).reduce (x w) (m w)) (names label n) ∧
    result.1 = fun w => t.last I n (x w) (m w) := by
  induction n generalizing result with
  | zero =>
    rw [sumcheck,pass_pure] at ok
    subst result
    exact ⟨Follows.done x,rfl⟩
  | succ n ih =>
    rw [sumcheck] at ok
    simp only [pass_bind,pass_pure] at ok
    obtain ⟨r,hr,rest,tail,rfl⟩ := ok
    have now : t.step n = extend r := by simpa using agree n (by omega)
    have first := Ticket.follows _ _ hr t (by
      intro w
      change cast _ r = t.step n ((x w).y 0)
      rw [now]
      exact cast_step (congrFun (h w).symm 0) r)
      (fun w z => Sumcheck.advance (x w,(m w).1) z)
    have later : ∀ i < n, t.step i = rest.2 i := by
      intro i hi
      simpa only [ite_eq_right (Nat.ne_of_lt hi)] using agree i (by omega)
    obtain ⟨next,last⟩ := ih _ _ _ tail later
    rw [← now] at next last
    exact ⟨first.bind (fun w y => (steps I n).reduce y (m w).2) next,last⟩

theorem switch_ok (n : ℕ) (x : Pads → FState n) (m : Pads → Messages GF128 n)
    {result} (ok : Pass l (switch label n x m) result)
    (agree : ∀ i < n, t.frob i = result i) :
    Follows t l (fun w => (switches I n).reduce (x w) (m w)) (names label n) := by
  induction n generalizing result with
  | zero => exact Follows.done x
  | succ n ih =>
    rw [switch] at ok
    simp only [pass_bind,pass_pure] at ok
    obtain ⟨r,hr,rest,tail,rfl⟩ := ok
    have now : t.frob n = r := by simpa using agree n (by omega)
    have first := Ticket.follows _ _ hr t (fun _ => now.symm)
      (fun w z => Frobenius.advance (x w) (m w).1 z)
    have next := ih _ _ tail (by
      intro i hi
      simpa only [ite_eq_right (Nat.ne_of_lt hi)] using agree i (by omega))
    rw [← now] at next
    exact first.bind (fun w y => (switches I n).reduce y (m w).2) next

end Proofs
end Ironwood.Boundary.RSM2.InnerCheck
