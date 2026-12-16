module
public import Ironwood.Online.Accounts

/-! No setup event is needed. Both caps are deterministic. -/
@[expose] public section
noncomputable section
namespace Ironwood.Online.Setup
open Ironwood.Outer
def standard : Setup := ⟨RS.primary,RS.secondary⟩
theorem valid (s : Setup) : Valid s := by
  have h := RS.valid s.first s.second RS.exitCode (fun _ => none) (fun _ => none) (fun _ => none)
  exact ⟨h.start,h.middle⟩
end Ironwood.Online.Setup
