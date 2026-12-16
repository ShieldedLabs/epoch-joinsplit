module
public import library.Coding.Interleaving
public import Mathlib.Algebra.BigOperators.Fin

@[expose] public section
namespace Ironwood.Coding
open DriftLab.Binary

/-- Little-endian coefficient indices. -/
def index (t : ℕ) : Bits t ≃ Fin (2^t) :=
  ((Equiv.refl _).arrowCongr finTwoEquiv.symm).trans finFunctionFinEquiv

end Ironwood.Coding
