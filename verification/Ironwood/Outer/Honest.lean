module
public import Ironwood.Outer.Fold

/-! Follow the honest table through the same four moves as the verifier.
The original table remains pinned. Only the close changes the private table. -/
@[expose] public section
noncomputable section
namespace Ironwood.Outer
open DriftLab Binary Folding
open scoped Classical

variable {F I D : Type} [Field F] {s : Shape} {n : ℕ} (O : D → Type)
  [Fintype I] [Fintype F] (v : View F I s.m s.depth) (bad : Pins F s → Prop)
  (original : Table F s.m s.depth)

namespace Fold

def Announced.valid (a : Announced F s n) (t : Table F s.m (n+1)) :=
  Wire.valid v original a.state t ∧ a.header.packet = packet a.state t

def Probed.valid (z : Probed F s n) (t : Table F s.m (n+1)) :=
  z.toAnnounced.valid v original t

def Answered.valid (y : Answered F s n) (t : Table F s.m (n+1)) :=
  y.toProbed.valid v original t ∧ y.endpoints = answer y.points t

theorem announce_honest (n : ℕ) :
    Preserves (announce O v bad n) (Wire.valid v original) (Announced.valid v original) := by
  intro l x t h u inv run
  change some (Wire.header x t,t) = some (h,u) at run
  cases run
  exact ⟨Announced.mk x (Wire.header x t),rfl,inv,Wire.honest_packet x t inv.2⟩

theorem probe_honest (n : ℕ) :
    Preserves (probe O v bad n) (Announced.valid v original) (Probed.valid v original) := by
  intro l a t m u inv run
  simp [probe,Algo.replay,Option.bind_eq_some_iff] at run
  obtain ⟨⟨p,hit⟩,eq⟩ := run
  cases eq
  exact ⟨Probed.mk a p default,by simp [probe,Algo.replay,hit],inv⟩

theorem reply_honest (n : ℕ) :
    Preserves (reply O v bad n) (Probed.valid v original) (Answered.valid v original) := by
  intro l z t e u inv run
  change some (answer z.points t,t) = some (e,u) at run
  cases run
  exact ⟨Answered.mk z (answer z.points t),rfl,inv,rfl⟩

omit [Fintype F] in
/-- Once the messages agree, every possible draw preserves the invariant.
The exact equations require a passing tag, just as in DriftLab. -/
theorem advance_valid (y : Answered F s n) (t : Table F s.m (n+1))
    (h : y.valid v original t) (c : Coins F s n) :
    Wire.valid v original (y.next c) (fold c.2.1 t) := by
  obtain ⟨⟨⟨⟨pin,path,holds⟩,lin⟩,header⟩,endpoints⟩ := h
  unfold Answered.next
  rw [header,endpoints]
  exact ⟨⟨pin,congrArg (fold c.2.1) path,
    fun pass => advance_exact _ _ _ _ (holds pass.1) pass.2⟩,
    Wire.stays_linear y.state lin _ _ _ c⟩

theorem close_honest (n : ℕ) :
    Preserves (close O v bad n) (Answered.valid v original) (Wire.valid v original) := by
  intro l y t i u inv run
  change Answered F s n at y
  simp only [close, Algo.replay_bind, Option.bind_eq_some_iff, Prod.exists,
    Algo.replay, Option.some.injEq] at run
  obtain ⟨j,r,hs,rfl,rfl⟩ := run
  obtain ⟨c,hc,rfl⟩ := search_replay _ _ hs
  refine ⟨y.next c,?_,advance_valid v original y t inv c⟩
  simp [close,Algo.replay_bind,hc,Algo.replay]

end Fold

open Fold

/-- Changing only the message representation preserves the same invariant. -/
private theorem repack {Q M N : Type} {A : Q → Type} [DecidableEq Q]
    {X Y : Boundary A} {r : Reduction X Y M} {P S}
    (e : M ≃ N) (preserves : Preserves r P S) :
    Preserves (r.repack e id (potential := Y.potential)) P S := by
  intro l x t m u inv run
  simp only [Reduction.repack,Algo.replay_bind,Option.bind_eq_some_iff,
    Algo.replay,Option.some.injEq,Prod.mk.injEq] at run
  obtain ⟨⟨msg,z⟩,h,rfl,rfl⟩ := run
  obtain ⟨y,hr,hy⟩ := preserves l x t msg z inv h
  refine ⟨y,?_,hy⟩
  simp only [Reduction.repack,Algo.replay_bind,Equiv.symm_apply_apply,hr,
    Option.bind_some,Algo.replay,id_eq]

theorem step_honest (n : ℕ) :
    Preserves (step O v bad n) (Wire.valid v original) (Wire.valid v original) := by
  apply repack Wire.pack
  exact (announce_honest O v bad original n).compose (
    (probe_honest O v bad original n).compose (
      (reply_honest O v bad original n).compose (close_honest O v bad original n)))

end Ironwood.Outer
