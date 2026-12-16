import Model

namespace Ironwood.R1CS.Circuit.JoinSplit

/-- Read a packed witness or public word, using zero outside the allocated prefix. -/
def wordAt {n : Nat} (W : Witness n) (i : Nat) : Word :=
  if h : i < n then W ⟨i,h⟩ else 0#64

end Ironwood.R1CS.Circuit.JoinSplit
