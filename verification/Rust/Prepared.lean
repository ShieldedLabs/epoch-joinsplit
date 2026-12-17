import Rust.Extras
import Rust.Knowledge

/-! The key contains exactly the seed, layout and circuit of the
prepared instance. The extractor uses this single layout for all
adversaries and all query budgets. -/
noncomputable section
namespace Ironwood.Verifier.Rust
open Aeneas Aeneas.Std Result
open epoch_joinsplit composition.recovery composition.layout
open Ironwood.Boundary Ironwood.Boundary.Compression Ironwood.Composition
open EntryCodec Ironwood.Boundary.Simulator.Flow
open Draw (bind_eq_ok post)
set_option maxHeartbeats 800000
set_option maxRecDepth 6000

variable {T : Type} {instanceData : Compiled T} {setup : Slice U8} {key : Key T}

theorem assembled (run : Key.new_checked instanceData setup = ok (some key)) :
    setup.val = [] ∧ key.circuit = instanceData.circuit ∧ key.layout = instanceData.layout ∧
      key.domain = instanceData.domain ∧ outer.Key.new instanceData.masks = ok key.outer := by
  unfold Key.new_checked at run
  simp only [core.slice.Slice.is_empty,Slice.length,bind_ok,decide_eq_true_eq] at run
  split at run
  · rename_i empty
    obtain ⟨k,built,eq⟩ := bind_eq_ok run
    simp at eq
    subst key
    exact ⟨List.length_eq_zero_iff.mp empty,rfl,rfl,rfl,built⟩
  · simp at run

theorem knowledge_checked {C : R1CS.ChipCircuit} (kernel : Certified C)
    (ev : composition.bridge.CircuitEvaluation T) (privateAt : Fin N → Option Slot)
    {bitmap : Slice U64}
    (scheduled : outer.layout.MaskSchedule.build = ok instanceData.masks)
    (allocated : CompositionLayout.extras 21#usize instanceData.masks bitmap =
      ok (.Ok instanceData.layout))
    (built : Key.new_checked instanceData setup = ok (some key))
    (dims : ev.verifier_dimensions instanceData.circuit = ok (21#usize,17#usize,26#usize))
    (pairing : CircuitPairing kernel.dimensions ev instanceData.circuit privateAt) :
    ∃ layout, PadSum.Placed instanceData.layout layout ∧ layout.privateAt = privateAt ∧
      ∀ (u : Security.Setup) (q : ℕ) (adv : Security.Game (Security.Public × Security.Proof)),
      adv.within q → failure (acceptsCall ev key)
        (extractor kernel layout (Channel.seed (bytes instanceData.domain.val))) u adv ≤
        Security.knowledgeError q := by
  obtain ⟨_,c,l,d,k⟩ := assembled built
  obtain ⟨L,place,priv⟩ := PadSum.place
    (PadSum.extras (post scheduled MaskRuns.build) allocated) privateAt
  refine ⟨L,place,priv,?_⟩
  intro u q adv cap
  rw [← d]
  apply knowledge_bound kernel L ev key u scheduled k _ _ _ q adv cap
  · rw [c]; exact dims
  · rw [l]; exact place
  · rw [c,priv]; exact pairing

end Ironwood.Verifier.Rust
