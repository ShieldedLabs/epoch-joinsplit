import Proofs.Curve.VariableBase.Loop.Bases

namespace Ironwood.R1CS.Circuit.JoinSplit.VariableBase.Four
open PointFrame PositionalPorts PoseidonProof
set_option maxRecDepth 8192
open RecoveryJoinSplit.PallasGroup (G forget)
local instance : Fact RecoveryJoinSplit.baseModulus.Prime := ⟨RecoveryJoinSplit.Tangent.basePrime⟩

def tablePin (i : Fin 8) := 9191+2301*i.val
def Table (w : Nat → Bool) (p n : G) := ∀ i : Fin 8,
  PointAt w (tablePin i) (forget (FourWindows.entry p n i)) ∧
    FourAdd.TangentAt w (tablePin i+2046) (FourWindows.entry p n i)

private def plusAt (b : ChipBody) (x y r : Nat) : Option {e // DoubleAddFrame.fieldAdd b e x y r} := Id.run do
  for e in [:64*b.packets] do
    if (b.localB.pins e).contains (r-513) then
      if h : DoubleAddFrame.fieldAdd b e x y r then return some ⟨e,h⟩
  return none

private def certifyEntry {C} (o : Ops C) (g : GroupMember C) (inv : Nat) (i : Fin 8) :
    Option (PLift (Global C fun W => ∀ p n : G, Seeds (g.group.pinVal W inv) p n →
      PointAt (g.group.pinVal W inv) (tablePin i) (forget (FourWindows.entry p n i)) ∧
      FourAdd.TangentAt (g.group.pinVal W inv) (tablePin i+2046) (FourWindows.entry p n i))) := do
  let pin := tablePin i
  let sum ← add o g.group inv (left i) (right i) (cache i) pin
  let sq ← squareAt o g.group inv pin (pin+510)
  let twice ← plusAt g.group.body (pin+510) (pin+510) (pin+1278)
  let thrice ← plusAt g.group.body (pin+510) (pin+1278) (pin+2046)
  if hi : inv<g.group.invocations then
    return ⟨by
      intro pub W sat layout p n s
      obtain ⟨a,b,l,r,xx,eqn⟩ := pair _ _ _ s i
      have atPin := sum.down sat layout a b l r xx
      rw [eqn] at atPin
      have bits := sq.down sat layout _ atPin
      have val := readsOfBits (fun k hk => bits ⟨k,hk⟩)
      have holds := C.frameHolds_of_checkedPlacement layout sat g.member hi
      have dbl := PointFrame.add holds sat.1.2.2.1 twice.prop val val
      have result := PointFrame.add holds sat.1.2.2.1 thrice.prop val dbl
      exact ⟨atPin,fun k => readBit result k.isLt⟩⟩
  else none

def table {C} (o : Ops C) (g : GroupMember C) (inv : Nat) :
    Option (PLift (Global C fun W => ∀ p n : G, Seeds (g.group.pinVal W inv) p n → Table (g.group.pinVal W inv) p n)) := do
  let f := certifyEntry o g inv
  if h : (List.finRange 8).all (fun i => (f i).isSome) then
    return ⟨fun sat layout p n s i => ((f i).get (List.all_eq_true.mp h _ (List.mem_finRange _))).down sat layout p n s⟩
  else none

end Ironwood.R1CS.Circuit.JoinSplit.VariableBase.Four
