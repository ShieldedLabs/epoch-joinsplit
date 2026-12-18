import Review.Sender.InnerReplay

/-! At the honest pad the sender follows the original Drift reduction.
Tape entries beyond the remaining rounds are irrelevant. -/
noncomputable section
namespace Review.InnerSender
open Drift Ironwood Boundary Inner InnerCheck Composition Check
open scoped Classical BigOperators
set_option synthInstance.maxSize 5000
set_option maxRecDepth 5000
set_option maxHeartbeats 350000

variable (I : Circuit) (bits : Bits) (p : Pads) (h : History) (t : InnerTape)

def scRun (n : ℕ) (x : State n) :=
  run t.oracle ((Sumcheck.rounds (Ironwood.BinaryR1CS.source I (fun _ => bits) skipNodes)
    InnerTape.replies n).prove x bits)

def scEnd (n : ℕ) (x : State n) (m : Msg n) :=
  run t.oracle ((Sumcheck.rounds (Ironwood.BinaryR1CS.source I (fun _ => bits) skipNodes)
    InnerTape.replies n).reduce x m)

def swRun (packed : Packed) (n : ℕ) (x : FState n) :=
  run t.oracle ((Frobenius.rounds gf128TraceBasis (fun _ => bits) (Ironwood.BinaryR1CS.publicHolds I)
    InnerTape.switchOracle n).prove x packed)

theorem scStep (n : ℕ) (x : State (n+1)) :
    scRun I bits t (n+1) x =
      let a := pair I bits x
      let tail := scRun I bits t n (Sumcheck.advance (x,a) (t.step n (x.y 0)))
      ((a,tail.1),tail.2) := by
  rw [scRun,Sumcheck.rounds]
  simp only [Reduction.compose]
  erw [Inner.run_bind,Inner.run_bind,Inner.run_bind]
  rfl

theorem swStep (packed : Packed) (n : ℕ) (x : FState (n+1)) :
    swRun I bits t packed (n+1) x =
      let a := Frobenius.upper x packed
      let tail := swRun I bits t packed n (Frobenius.advance x a (t.frob n))
      ((a,tail.1),tail.2) := by
  rw [swRun,Frobenius.rounds]
  simp only [Reduction.compose]
  erw [Inner.run_bind,Inner.run_bind,Inner.run_bind]
  rfl

theorem atPad {A : Type} [CommRing A] [CharP A 2] {n : ℕ}
    (a : A) (mask : Pads → Messages A (n+1)) : (head p a mask p).1 = a := by
  simp only [head,add_assoc,CharTwo.add_self_eq_zero,add_zero]

theorem scCorrect (n : ℕ) (slot : Fin n → Fin 31) (x : Pads → State n) (mask : Pads → Msg n)
    (same : ∀ w, (x w).y = (x zeroPads).y) (r : Rounds n)
    (ok : Pass h (rounds I bits p n slot x mask same) r) (agree : ∀ i < n, t.step i = r.coins i) :
    scRun I bits t n (x p) = (r.clear,bits) ∧ scEnd I bits t n (x p) r.clear = r.last p := by
  induction n with
  | zero =>
    rw [rounds,pass_pure] at ok
    subst r
    exact ⟨rfl,rfl⟩
  | succ n ih =>
    rw [rounds] at ok
    simp only [pass_bind,pass_pure] at ok
    obtain ⟨⟨j,v⟩,_,s,tail,rfl⟩ := ok
    have now : t.step n = extend v := by simpa using agree n (by omega)
    obtain ⟨clear,last⟩ := ih _ _ _ _ _ tail (fun i hi => by
      simpa only [ite_eq_right (ne_of_lt hi)] using agree i (by omega))
    simp only [advance,← now] at clear last
    erw [atPad p (pair I bits (x p)) mask] at clear last
    constructor
    · rw [scStep]
      dsimp only
      rw [clear]; rfl
    · exact last

theorem swCorrect (packed : Packed) (n : ℕ) (slot : Fin n → Fin 31)
    (x : Pads → FState n) (mask : Pads → Messages GF128 n) (r : Switches n)
    (ok : Pass h (switches p packed n slot x mask) r) (agree : ∀ i < n, t.frob i = r.coins i) :
    swRun I bits t packed n (x p) = (r.clear,packed) := by
  induction n with
  | zero =>
    rw [switches,pass_pure] at ok
    subst r
    rfl
  | succ n ih =>
    rw [switches] at ok
    simp only [pass_bind,pass_pure] at ok
    obtain ⟨⟨j,v⟩,_,s,tail,rfl⟩ := ok
    have now : t.frob n = v := by simpa using agree n (by omega)
    have clear := ih _ _ _ _ tail (fun i hi => by
      simpa only [ite_eq_right (ne_of_lt hi)] using agree i (by omega))
    simp only [update,atPad,← now] at clear
    rw [swStep]
    dsimp only
    rw [clear]; rfl

end Review.InnerSender
