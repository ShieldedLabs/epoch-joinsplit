import Boundary.Compression.OuterSimulation
import Boundary.Reference

/-!
# Recovery knowledge with one random compression function

The adversary and verifier see the same table, including counter zero.
A fixed domain digest and layout are public before any adversary queries.
Only the verifier parses proof bytes. Extraction replays against the completed
log to recover the three exits, then uses the typed proof's backward decoder.
-/
noncomputable section
namespace Ironwood.Boundary.RSM3.Compression
open Security Simulator.Flow RecoveryJoinSplit
open scoped Classical
set_option maxRecDepth 6000
set_option maxHeartbeats 800000

variable {C : R1CS.ChipCircuit} (kernel : Certified C) (layout : Composition.Layout)
    (seed : Digest)

def verifier : Verify :=
  Pipe.verifier (fun _ => layout) (fun _ => seed) kernel.dimensions

def exits := (Pipe.reader (fun _ => layout) (fun _ => seed) kernel.dimensions).reader

def extractor : Extractor := fun u x π log =>
  (exits kernel layout seed u x π log).bind fun z =>
    Reference.extract kernel.certificate.root.groups layout.privateAt x z (Raw.entries log)

theorem limits (u : Setup) : VerifierLimits (verifier kernel layout seed) u :=
  (Pipe.verified (fun _ => layout) (fun _ => seed) kernel.dimensions kernel.certificate
    layout.privateAt (fun _ => rfl)).limits u (always_ready u)

theorem knowledge (u : Setup) (q : ℕ) :
    Knowledge (verifier kernel layout seed) u q (extractor kernel layout seed) := by
  have same : extractor kernel layout seed =
      backwardDecoder kernel.dimensions kernel.certificate layout.privateAt
        (exits kernel layout seed) := by
    funext v x π l
    simp only [extractor,backwardDecoder,fromTable]
    cases exits kernel layout seed v x π l <;> rfl
  rw [same]
  exact (Pipe.verified (fun _ => layout) (fun _ => seed) kernel.dimensions kernel.certificate
    layout.privateAt (fun _ => rfl)).knowledge u (always_ready u) q

theorem extracts_iff (e : Extractor) (u : Setup) (x : Public) (π : Proof) (l : History) :
    extracts e u x π l ↔ ∃ (s : Statement) (t : Transfer),
      Statement.decode x = some s ∧ s.encode = x ∧ e u x π l = some t ∧
      RecoveryJoinSplit.opens Orchard.parameters s t := by
  constructor
  · rintro ⟨t,⟨s,rfl,valid⟩,found⟩
    exact ⟨s,t,Statement.decode_encode s,rfl,found,valid⟩
  · rintro ⟨s,t,_,encoded,found,valid⟩
    exact ⟨t,⟨s,encoded,valid⟩,found⟩

end Ironwood.Boundary.RSM3.Compression
