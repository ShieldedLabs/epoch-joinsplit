import Drift.Core.Oracle
import Drift.FiatShamir.Compression

/-! A simulator chooses an entire outcome before it sees the observer's
continuation. A published proof comes with a table preserving all prior
answers. Refusal resumes the observer on the prior table itself. -/
noncomputable section
namespace Review.Prefix
open Drift Finset
open FiatShamir.Blake3 (Digest)
open scoped Classical BigOperators

variable {Q : Type} {O : Q → Type} [DecidableEq Q] [∀ i, Fintype (O i)] [∀ i, Nonempty (O i)] in
def yes (l : Drift.Log O) (p : Algo O Bool) :=
  p.expect l fun _ b => if b then 1 else 0

namespace Rank

section
variable {Q : Type} {O : Q → Type} [DecidableEq Q]

def Preserves (h l : Drift.Log O) := ∀ i a, h.lookup i = some a → l.lookup i = some a

structure Sampler (P : Type) (h : Drift.Log O) where
  Coins : Type
  [finite : Fintype Coins]
  [inhabited : Nonempty Coins]
  draw : Coins → Option (P × {l : Drift.Log O // Preserves h l})

attribute [instance] Sampler.finite Sampler.inhabited

variable [∀ i, Fintype (O i)] [∀ i, Nonempty (O i)] {P : Type} {h : Drift.Log O} (d : Digest)

def Sampler.run (s : Sampler P h) (after : Digest → Option P → Algo O Bool) :=
  𝔼 i, match s.draw i with
    | none => yes h (after d none)
    | some (p,l) => yes l.val (after d (some p))

end

end Rank
end Review.Prefix
