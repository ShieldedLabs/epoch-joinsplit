import Checks
import Boundary.EndToEnd
import Boundary.Typed

/-!
# Do accepted byte proofs really yield the typed transcripts?

This cross-check imports both proofs. The typed proof never imports this
file. Compare the experiments by coupling them, without equating one
typed query to one compression call. The two extractors must return the
same transfer for the same public bytes, even when many transfers exist.
-/
noncomputable section
namespace Ironwood.Boundary.RSM2
open Security Simulator.Flow
open scoped Classical
set_option maxRecDepth 6000
set_option maxHeartbeats 1200000

variable {C : R1CS.ChipCircuit} (kernel : Certified C) (p : Placement.Checked) (seed : Digest)

def agree (bind : Typed.StatementRule) (h : Online.Log) (v : View) :=
  ∃ t w, Typed.accepts kernel p bind h v.x t ∧
    Typed.extract kernel p v.x t (Online.raw h) = some w ∧
    extract kernel p seed v.x v.proof v.log = some w ∧ Opens v.x w

/-- For every nontrivial byte budget there is a joint experiment with
exactly the byte experiment's observable distribution. Failure to exhibit
a common opening on acceptance costs at most the existing byte bound. -/
theorem agreement {q : ℕ} (a : Game (Public × Proof)) (cap : a.within q)
    (small : q + verifierCalls < 2^128) :
    ∃ (bind : Typed.StatementRule) (run : DriftLab.Algo Online.Oracle View),
      (∀ event : View → Prop,
        (Raw.run (p.verify kernel (fun _ => seed)) unused a).prob
          (fun l (x,π,b) => event ⟨Raw.history l,x,π,b⟩) =
        run.prob (fun _ v => event v)) ∧
      run.prob (fun h v => v.accepted = true ∧ ¬agree kernel p seed bind h v) ≤
        knowledgeError q := by
  let m := Pipe.simulation (fun _ => p.layout) unused (fun _ => seed) kernel.dimensions
    kernel.certificate small p.layout.privateAt (fun _ => rfl) a cap
  let bind : Typed.StatementRule := fun h s pin => (m.choose h s pin).1
  refine ⟨bind,m.program,m.law,?_⟩
  let bad := Failure kernel.dimensions kernel.certificate (setup unused) m.choose
  have bound : m.program.prob (fun h _ => bad h) ≤ Composition.ceiling (q + verifierCalls) :=
    (extraction_bound kernel.dimensions kernel.certificate (always_ready unused).valid
      m.choose m.program).trans m.cost
  have both : m.program.prob (fun h v => bad h ∨ m.exception h v) ≤
      m.program.prob (fun h _ => bad h) + m.program.prob m.exception := by
    unfold DriftLab.Algo.prob
    rw [← DriftLab.Algo.expect_add]
    apply DriftLab.Algo.expect_mono
    intro h v
    split_ifs <;> norm_num
    tauto
  refine le_trans (m.program.prob_le_of_replay ?_) (both.trans ((add_le_add bound m.loss).trans ?_))
  · rintro h v path ⟨yes,miss⟩
    by_cases ex : m.exception h v
    · exact Or.inr ex
    obtain ⟨t,eq,pass,decode⟩ := m.replay h v path ex yes
    left
    refine ⟨t,?_⟩
    dsimp only
    rw [eq]
    refine ⟨pass,?_⟩
    rintro ⟨w,found,valid⟩
    apply miss
    have accepted : Typed.accepts kernel p bind h v.x t := ⟨eq.symm,pass⟩
    refine ⟨t,w,accepted,Typed.agrees kernel p accepted.2 found,?_,valid⟩
    have result := decode w found
    apply p.preserves kernel (fun _ => seed) unused
    unfold Placement.Checked.recover
    rw [Index.decoder_eq]
    exact result
  · unfold Composition.ceiling reserve knowledgeError
    push_cast
    ring_nf
    exact le_rfl

run_cmd auditAxioms [``agreement]
end Ironwood.Boundary.RSM2
