/-! Binary rank-1 constraint systems. The first p witness bits are public. -/
namespace Review

structure R1CS (p : Nat) where
  witnessBits : Nat
  publicFits : p ≤ witnessBits
  constraints : Nat
  -- Each list selects the witness bits to XOR in one linear form.
  (a b c : Fin constraints → List (Fin witnessBits))

abbrev R1CS.Witness {p : Nat} (k : R1CS p) :=
  Fin k.witnessBits → Bool

def R1CS.Satisfies {p : Nat} (k : R1CS p) (x : Fin p → Bool) (w : k.Witness) : Prop :=
  let dot := fun indices => List.foldr (fun j b => w j ^^ b) false indices
  (∀ j : Fin p, w (j.castLE k.publicFits) = x j) ∧
  (∀ i, (dot (k.a i) && dot (k.b i)) = dot (k.c i))

end Review
