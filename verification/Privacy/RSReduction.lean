import Privacy.RSTrial
import Privacy.RSSender

/-! Sufficient local identities for using the reduced, deterministic check.
All equations here concern differences, so the public target cancels. -/
noncomputable section
namespace Ironwood.Privacy.RS.Concrete
open Drift.Core Ironwood.Composition
open scoped Classical
set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096

/-- A coordinate description must describe the same masks, all three
encoded trees, and every disclosed field, including derived coordinates.
The sender supplies the local equations and reduced rank certificates. -/
structure Reduction (p : Plan) (c : Claim) where
  s : Sender (fun w => c.form w = 0)
  slots : s.tape.scatter = scatter
  first : s.tape.first.encode = p.tape.first.encode
  middle : s.tape.middle.encode = p.tape.middle.encode
  last : s.tape.last.encode = p.tape.last.encode
  opened₁ : s.tape.first.opened = p.tape.first.opened
  opened₂ : s.tape.middle.opened = p.tape.middle.opened
  opened₃ : s.tape.last.opened = p.tape.last.opened
  fields : ∀ x y, (s.mask x,s.tape.view x) = (s.mask y,s.tape.view y) → p.view x = p.view y

namespace Reduction
variable {p : Plan} {c : Claim} (h : Reduction p c)
include h

theorem pass : p.pass c := by
  obtain ⟨onto,u,zero,m₁,m₂,m₃⟩ := h.s.blocks.pass (h.s.blocks.checked h.s.reduced)
  have replay (x : Word) (hx : c.form x = 0) (r : Masks)
      (same : h.s.tape.view (h.s.tape.scatter r) = h.s.tape.view x) :
      p.view (scatter r) = p.view x := by
    have l := h.s.replay 0 (map_zero _) r
    have k := h.s.replay x hx 0
    simp only [zero_add,same] at l
    simp only [map_zero,add_zero] at k
    rw [← h.slots]
    apply h.fields
    rw [same]
    exact l.trans k.symm
  constructor
  · rintro _ ⟨x,rfl⟩
    obtain ⟨r,hr⟩ := onto (h.s.tape.view x.val)
    exact ⟨r,replay x.val x.property r hr⟩
  · refine ⟨u,(replay 0 (map_zero _) u (zero.trans (map_zero _).symm)).trans (map_zero _),?_⟩
    change p.tape.first.Moves (scatter u) ∧ p.tape.middle.Moves (scatter u) ∧
      p.tape.last.Moves (scatter u)
    simp only [Stage.Moves,h.slots,h.first,h.middle,h.last,h.opened₁,h.opened₂,h.opened₃] at m₁ m₂ m₃
    exact ⟨m₁,m₂,m₃⟩

theorem release (abort value : ℝ) : p.release c abort none value = value :=
  ite_eq_left h.pass

end Reduction
end Ironwood.Privacy.RS.Concrete
