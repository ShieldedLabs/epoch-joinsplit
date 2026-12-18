import Review.Sender.InnerPublic
import Review.Sender.InnerHonest
import Review.Challenges.Logged

/-! Compare successful histories one ciphertext at a time. When a
ciphertext component disagrees, both continuations have zero weight. -/
noncomputable section
namespace Review.InnerSender
open Fields Finset
open Drift Ironwood Boundary Inner InnerCheck Composition Check
open scoped Classical BigOperators
set_option synthInstance.maxSize 5000
set_option maxRecDepth 5000
set_option maxHeartbeats 650000

variable {Q A : Type} {O : Q → Type} [∀ q, Fintype (O q)]

theorem releaseEq (s : Check O A) {f g : Log O → A → ℝ}
    (eq : ∀ l a, f l a = g l a) : released s f = released s g := by
  rw [show f = g from funext fun l => funext (eq l)]

variable [∀ q, Nonempty (O q)]

theorem releaseZero (s : Check O A) {f : Log O → A → ℝ} (zero : ∀ l a, f l a = 0) :
    released s f = 0 := by
  unfold released
  induction s.run generalizing f with
  | done a => cases a with
    | none => rfl
    | some a => exact zero [] a
  | query k next ih =>
    rw [logged]
    exact (expect_congr rfl (fun y _ => ih y (fun l a => zero _ a))).trans (Fintype.expect_const _)

theorem releaseHit {s : Check O A} {f : Log O → A → ℝ} (hit : released s f ≠ 0) :
    ∃ l a, f l a ≠ 0 := by
  by_contra! all
  exact hit (releaseZero s all)

def Rounds.trace {n : ℕ} (r : Rounds n) : SumTrace n := ⟨r.ids,r.last,r.coins⟩
def Switches.trace {n : ℕ} (r : Switches n) : SwitchTrace n := ⟨r.ids,r.coins⟩

variable (I : Circuit) (bits : Bits) (t : InnerTape)

theorem scWitness (n : ℕ) (x : State n) : (scRun I bits t n x).2 = bits := by
  induction n with
  | zero => rfl
  | succ n ih => rw [scStep]; exact ih _

theorem swWitness (packed : Packed) (n : ℕ) (x : FState n) :
    (swRun I bits t packed n x).2 = packed := by
  induction n with
  | zero => rfl
  | succ n ih => rw [swStep]; exact ih _

def sumMessages := (scRun I bits t 21 (initial I bits t)).1
def terminal := scEnd I bits t 21 (initial I bits t) (sumMessages I bits t)
def switchMessages := (swRun I bits t (Frobenius.pack gf128TraceBasis bits) 7
    (entry I bits t (terminal I bits t))).1

private theorem splitPair {U V : Type} (z : U × V) (b : V) (eq : z.2 = b) : z = (z.1,b) := by rw [← eq]
attribute [local irreducible] scRun swRun scEnd
theorem parts : t.clear I bits =
    ⟨skipMessage I bits t.high,sumMessages I bits t,
      (values I bits (terminal I bits t)).1,(values I bits (terminal I bits t)).2,
      switchMessages I bits t⟩ :=
  assemble I bits t (sumMessages I bits t) (terminal I bits t) (switchMessages I bits t)
    (splitPair _ _ (scWitness I bits t 21 (initial I bits t))) rfl
    (splitPair _ _ (swWitness I bits t _ 7 (entry I bits t (terminal I bits t))))

end Review.InnerSender
