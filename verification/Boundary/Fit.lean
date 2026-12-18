import Boundary.Placement

/-! A public layout for honest attempts, independent of the statement and
transfer. The proof uses the checked properties of the addresses.
Any other covering layout works as well. -/
namespace Ironwood.Boundary.Placement
open Ironwood.Composition Ironwood.Privacy

/-- Give the live private pairs, pads and helpers consecutive free slots
in logical order. Pairs below 13 are read from the public statement. -/
private def propose (C : R1CS.ChipCircuit) : Array Nat := Id.run do
  let mut a := Array.replicate size N
  for g in C.groups do
    for i in [:g.invocations] do
      let base := g.wordBase + i*g.body.wordStride
      for k in [:g.body.usedWords] do
        a := a.setIfInBounds ((base+k)/2) 0
  let mut free := #[]
  for j in [16384:N] do
    unless Mask.reserved 13 j do free := free.push j
  let mut next := 0
  for i in [13:size] do
    if i ≥ N || a.getD i N != N then
      a := a.setIfInBounds i (free.getD next N)
      next := next+1
  return a

def fit? (C : R1CS.ChipCircuit) : Option {p : Checked // covers p.data C} := do
  let a := propose C
  if ok : check a ∧ covers a C then
    return ⟨ofCheck a ok.1,ok.2⟩
  else none

end Ironwood.Boundary.Placement
