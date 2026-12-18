import Boundary.Circuit
import Drift.Core.Proofs.Invocation
import Mathlib.Tactic.NormNum

/-! Soundness of the Recovery inner reduction in the ideal tagged experiment.
The statement and packed assignment are fixed before the adversary runs.
The public algorithm outputs a linear claim. No opening protocol is assumed. -/

noncomputable section
namespace Ironwood.Boundary.RecoveryInner
open Ironwood.Composition Ironwood.Inner Drift
open scoped Classical

/-- Clear prover messages and trial labels. An absent proof is rejected. -/
abbrev Message := Option ((((Unit × LaneSkip.Message GF128) ×
    ((Unit × Messages (Sumcheck.Message GF128) 21) × GF128 × GF128)) ×
    Messages GF128 7) × List Attempts.Label)
abbrev Claim := Drift.Binary.Functional Unit GF128 N

/-- Rejection yields no claim. -/
def holds (w : Packed) (y : Option Claim) :=
  ∃ d, y = some d ∧ ∑ i, d.coeff i * w i = d.value

/-- Recovery charges the most for the skip trial, with numerator 126 and
eight work bits. Every distinct trial counts, including abandoned attempts. -/
theorem trial_bound (i : Request) : cost work i.1 ≤ (63 : ℝ) / 2^135 := by
  rcases i.1 with e|⟨j,k⟩
  · cases e with
    | later a =>
      rcases a with a|h|u
      · simp only [cost]; split <;> norm_num [work,target128]
      · norm_num [cost,work,target128]
      · contradiction
    | packet _ | mix _ _ | skip _ => norm_num [cost,work,target128]
  · simp only [cost]; split <;> norm_num [work,target128]

theorem log_bound (l : Log Trial) :
    Log.weightedCount (fun i => cost work i.1) l ≤ l.length * ((63 : ℝ) / 2^135) := by
  induction l with
  | nil => simp [Log.weightedCount]
  | cons e l ih =>
    change cost work e.input.1 + Log.weightedCount (fun i => cost work i.1) l ≤ _
    rw [List.length_cons,Nat.cast_add,Nat.cast_one,add_mul,one_mul,add_comm]
    exact add_le_add ih (trial_bound e.input)

section Invocation
variable {C : Ironwood.R1CS.ChipCircuit} (k : Certified C)
  (s : RecoveryJoinSplit.Statement) (w : Packed)

local notation "I" => binary k.dimensions s.encode

/-- Invoke the tagged reduction at the certified instance. The caller forwards
the claim unchanged. Only extraction reads the transfer from the returned bits. -/
def caller : Scope (O := Trial)
    (.input (fun _ : Unit => RecoveryJoinSplit.opens RecoveryJoinSplit.Orchard.parameters s) Flat)
    (.input (Ironwood.BinaryR1CS.statement I (fixed w)) Flat)
    (.input (Attempts.lifted (Frobenius.output gf128TraceBasis (fixed w)
      (Ironwood.BinaryR1CS.publicHolds I))) (Option Packed))
    (.input (fun y v => v = w ∧ holds v y) (Option Packed))
    Message Message Unit Unit where
  enter _ _ := .done ()
  argument := id
  message := id
  resume _ _ y := .done y
  prepare _ u := .done ((),(),u)
  pack _ m v := .done (m,v)
  supply _ _ _ := some
  finish _ _ _ _ u := some (Ironwood.Recovery.transferOfWitness k.certificate
    (words k.dimensions u))

abbrev reduction := (caller k s w).invoke (check I w)

/-- Even the oracle queries are identical to those of the public verifier. -/
theorem public_eq : (reduction k s w).reduce = (check I 0).reduce := by
  unfold check
  rw [tagged_public I (fixed 0) closed work tries (fixed w)]
  funext x m
  exact Algo.bind_done ((check I w).reduce x m)

/-- The downstream witness, independently of the analysis opening, determines
the extracted transfer. -/
theorem extract_eq (l : Log Trial) (x : Unit) (m : Message) (v : Packed) :
    (reduction k s w).extract l x m v =
      some (Ironwood.Recovery.transferOfWitness k.certificate (words k.dimensions (bits v))) :=
  rfl

/-- Every extracted R1CS solution gives a valid transfer. At the other end,
the public prefix and final equation give a valid tagged output. These two
implications bound the caller's contribution by zero on every replay. -/
theorem caller_bounds (pub : Ironwood.BinaryR1CS.publicHolds I () (bits w)) :
    (caller k s w).Bounds (check I w) (fun _ => 0) := by
  intro p valid choose
  apply Algo.expect_le_of_replay
  rintro l ⟨⟨⟩,m,⟨⟩,y,z⟩ hit
  have same : some y = some z := (valid _ _ hit).2.2
  cases Option.some.inj same
  cases choose l ((),m,(),y,y) with
  | none => simp [Scope.gain, Drift.Boundary.input]
  | some v =>
    simp only [Scope.gain, caller, Attempts.protocol, Drift.Boundary.input,
      Option.bind_some, Option.some.injEq, exists_eq_left']
    apply add_nonpos <;> apply sub_nonpos.mpr
    · split
      · next sol =>
        have opens := Ironwood.Recovery.transferOfWitness_opens k.certificate s _
          (satisfies k.dimensions k.certificate.publicSize s.encode v ⟨⟨rfl,sol.1.2⟩,sol.2⟩)
        rw [ite_eq_left opens]
      · split <;> simp
    · split
      · next ok =>
        obtain ⟨d,eq,dot⟩ := ok.2
        have pack : v = Frobenius.pack gf128TraceBasis (bits w) :=
          ok.1.trans (Frobenius.pack_unpack gf128TraceBasis w).symm
        have prefixOk : Ironwood.BinaryR1CS.publicHolds I () (bits v) := by rw [ok.1]; exact pub
        rw [ite_eq_left ⟨d,eq,⟨pack,prefixOk⟩,dot⟩]
      · split <;> simp

theorem reduction_sound (pub : Ironwood.BinaryR1CS.publicHolds I () (bits w)) :
    Sound (reduction k s w) (Log.weightedCount (fun i => cost work i.1)) := by
  have h := Scope.sound (caller_bounds k s w pub) (tagged_sound work I (fixed w) closed tries)
  have prices : price (H := Unit) (N := N) (s := 10) (t := 4) work closed =
      fun i => cost work i.1 := funext (price_eq work closed)
  simpa only [zero_add,prices] using h

end Invocation

/-- If the final equation holds but the assignment fails to open the
statement, the probability of this event is bounded by the expected
sum of trial costs. The public run uses a dummy opening throughout. -/
theorem sound (C : Ironwood.R1CS.ChipCircuit) (k : Certified C)
    (s : RecoveryJoinSplit.Statement) (w : Packed)
    (pub : Ironwood.BinaryR1CS.publicHolds (binary k.dimensions s.encode) () (bits w))
    (adv : Algo Trial (Unit × Message)) :
    let I := binary k.dimensions s.encode
    let run := (check I 0).run adv
    run.prob (fun _ (_,_,y) => holds w y ∧
      ¬RecoveryJoinSplit.opens RecoveryJoinSplit.Orchard.parameters s
        (Ironwood.Recovery.transferOfWitness k.certificate (words k.dimensions (bits w)))) ≤
      run.expect [] (fun l _ => Log.weightedCount (fun i => cost work i.1) l) := by
  intro I run
  have pubRun : run = (reduction k s w).run adv := by
    unfold run Reduction.run
    rw [public_eq]
  rw [pubRun]
  have h := reduction_sound k s w pub adv
    (fun _ _ _ y => if holds w y then some w else none)
  refine le_trans ?_ h
  unfold Algo.prob Reduction.drift
  apply Algo.expect_mono
  rintro l ⟨⟨⟩,m,y⟩
  by_cases ok : holds w y
  · simp only [Drift.Boundary.input, Option.bind_some, extract_eq,
      Option.some.injEq, exists_eq_left', true_and, ok, ite_true]
    by_cases opens : RecoveryJoinSplit.opens RecoveryJoinSplit.Orchard.parameters s
        (Ironwood.Recovery.transferOfWitness k.certificate (words k.dimensions (bits w)))
      <;> simp [opens]
  · simp [ok,Drift.Boundary.input]

end Ironwood.Boundary.RecoveryInner
