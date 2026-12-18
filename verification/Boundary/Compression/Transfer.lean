import Security.Verifier
import Boundary.Compression.Verification
import Boundary.Compression.Ideal
import Boundary.Compression.Oracle
import Mathlib.Tactic.Linarith

/-! Sufficient conditions to move from an ideal log to the independent
security experiment. The hypotheses must be discharged before release. -/
noncomputable section
namespace Ironwood.Boundary
open Drift
open scoped Classical

structure View where
  log : Security.History
  x : Security.Public
  proof : Security.Proof
  accepted : Bool

variable {C : R1CS.ChipCircuit} (d : Dimensions C) (cert : Recovery.Certificate C)

-- Charge only the probability of breaking the simulation. The ideal
-- composition already accounts for failures of mathematical extraction.
def reserve (n : ℕ) : ℝ := 4 * (n : ℝ) * (n+1) / 2^256

/-- A distributional simulation must preserve the complete raw view including
the chosen public bytes. On good traces the extractor is restricted to those
bytes, the setup, the proof and the raw log. No access to ideal private data. -/
structure Simulation (v : Security.Verify) (u : Security.Setup) (q : ℕ)
    (recover : Decoder) (a : Security.Game (Security.Public × Security.Proof)) where
  program : Algo Online.Oracle View
  choose : Choose
  exception : Online.Log → View → Prop
  law : ∀ event : View → Prop,
    (Raw.run v u a).prob (fun l (x,p,b) => event ⟨Raw.history l,x,p,b⟩) =
    program.prob (fun _ z => event z)
  cost : program.expect [] (fun h _ => Composition.bound h) ≤
    Composition.ceiling (q + Security.verifierCalls)
  loss : program.prob exception ≤ reserve (q + Security.verifierCalls)
  replay : ∀ h z, program.replay h = some z → ¬exception h z → z.accepted = true →
    ∃ t : Composition.Transcript,
      let b := chosen choose h t
      b.1 = z.x ∧ t.Accepts (setup u t.outer.a) (binary d z.x) b.2 h ∧
      ∀ w, extract d cert (setup u t.outer.a) z.x b.2 h t = some w →
        recover u z.x z.proof z.log = some w

variable {d cert} {v : Security.Verify} {u : Security.Setup} {q : ℕ}

private theorem union_le {X : Type} (p : Algo Online.Oracle X)
    (a b : Online.Log → X → Prop) :
    p.prob (fun l x => a l x ∨ b l x) ≤ p.prob a + p.prob b := by
  unfold Algo.prob
  rw [← Algo.expect_add]
  apply Algo.expect_mono
  intro l x
  split_ifs <;> norm_num; tauto

theorem knowledge {recover : Decoder} (ready : Ready u)
    (sim : ∀ a : Security.Game (Security.Public × Security.Proof), a.within q →
      Nonempty (Simulation d cert v u q recover a)) : Security.Knowledge v u q recover := by
  intro a cap
  obtain ⟨m⟩ := sim a cap
  let bad (z : View) := z.accepted = true ∧ ¬ Security.extracts recover u z.x z.proof z.log
  let fail := Failure d cert (setup u) m.choose
  have math : m.program.prob (fun l _ => fail l) ≤ Composition.ceiling (q + Security.verifierCalls) :=
    (extraction_bound d cert ready.valid m.choose m.program).trans m.cost
  have price : m.program.prob (fun _ z => bad z) ≤
      m.program.prob (fun l z => fail l ∨ m.exception l z) := by
    apply Algo.prob_le_of_replay
    intro h z path miss
    by_cases ex : m.exception h z
    · exact Or.inr ex
    obtain ⟨t,eq,pass,decodes⟩ := m.replay h z path ex miss.1
    left
    refine ⟨t,?_⟩
    dsimp only
    rw [eq]
    refine ⟨pass,?_⟩
    rintro ⟨w,found,valid⟩
    exact miss.2 ⟨w,valid,decodes w found⟩
  have le := price.trans ((union_le m.program (fun l _ => fail l) m.exception).trans
    (add_le_add math m.loss))
  rw [← m.law bad] at le
  refine (Raw.combined v u a (fun l x p b => b = true ∧ ¬Security.extracts recover u x p l)).symm.le.trans
    (le.trans ?_)
  unfold Composition.ceiling reserve Security.knowledgeError
  push_cast
  ring_nf
  exact le_rfl

/-- The obligations for a concrete verifier end here. The honest prover and
the simulator play no part in this reduction. -/
theorem verification (recover : Decoder)
    (limits : ∀ z, Ready z → Security.VerifierLimits v z)
    (refineRun : ∀ z, Ready z → ∀ n, n + Security.verifierCalls < 2^128 →
      ∀ a : Security.Game (Security.Public × Security.Proof), a.within n →
      Nonempty (Simulation d cert v z n recover a)) :
    Verification Ready v recover where
  limits := limits
  knowledge z hz n := knowledge_of_bounded fun h =>
    knowledge hz (refineRun z hz n h)

end Ironwood.Boundary
