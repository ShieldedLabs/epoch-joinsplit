import Rust.FreeSlots

/-! Recover the mathematical placement from the same allocation
that returned the Rust layout. -/
noncomputable section
namespace Ironwood.Verifier.Rust.PadSum
open Aeneas Aeneas.Std Result
open epoch_joinsplit composition.layout Ironwood.Composition
open Draw (bind_eq_ok post)
set_option maxHeartbeats 1100000
set_option maxRecDepth 6900

theorem extras {masks l} {bitmap : Slice U64} (m : MaskRuns.Prepared masks)
    (run : CompositionLayout.extras 21#usize masks bitmap = ok (.Ok l)) :
    Bounds l := by
  unfold CompositionLayout.extras at run
  obtain ⟨_,_,run⟩ := bind_eq_ok run
  obtain ⟨start,_,run⟩ := bind_eq_ok run
  obtain ⟨n,len,run⟩ := bind_eq_ok run
  have valid : Valid ⟨bitmap,start,n⟩ := by
    have bound := post len (Native.powerOfTwo _ (by rw [m.width]; decide))
    rw [m.width] at bound
    exact bound
  obtain ⟨⟨res,s⟩,a,run⟩ := bind_eq_ok run
  cases res
  case Err => simp [core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
  obtain ⟨ha,vs⟩ := one valid a
  simp [core.result.Result.Insts.CoreOpsTry.branch] at run
  obtain ⟨⟨res,u⟩,b,run⟩ := bind_eq_ok run
  cases res
  case Err => simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
  obtain ⟨hb,vu⟩ := one vs b
  simp at run
  obtain ⟨⟨res,w⟩,frob,run⟩ := bind_eq_ok run
  cases res
  case Err => simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
  obtain ⟨vw,hf⟩ := take vu frob
  simp at run
  obtain ⟨⟨res,t⟩,helper,run⟩ := bind_eq_ok run
  cases res
  case Err => simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
  obtain ⟨vt,hh⟩ := take vw helper
  simp at run
  obtain ⟨⟨res,z⟩,skip,run⟩ := bind_eq_ok run
  cases res
  case Err => simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
  obtain ⟨vz,hs⟩ := take vt skip
  simp at run
  obtain ⟨⟨res,_⟩,pairs,run⟩ := bind_eq_ok run
  cases res
  case Err => simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
  obtain ⟨len,ok⟩ := collect vz pairs
  simp at run
  subst l
  exact ⟨m.folds,ha,hb,hh,hf,hs,len,ok⟩

end Ironwood.Verifier.Rust.PadSum
