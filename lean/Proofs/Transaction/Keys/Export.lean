import Proofs.Transaction.Keys.Derivation
import Proofs.Transaction.Root.Wiring

namespace Ironwood.R1CS.Circuit.JoinSplit.KeyDerivation
open NoteInput PositionalPorts PoseidonProof RecoveryJoinSplit RecoveryBlake2 PrfExport ParameterCheck
set_option maxRecDepth 8192
attribute [local irreducible] Orchard.parameters expandSeed sinsemillaHash Point.scale

structure Product (C : ChipCircuit) where
  group : ChipGroup
  inv : Nat
  base : Fin 4
  operand : Nat
  pin : Nat
  sound : Global C fun W => let w := group.pinVal W inv
    PointAt w pin (((bases Orchard.parameters).get base).scale (RecoveryJoinSplit.scalar (natAt w operand)))

private def nonzero {C : ChipCircuit} (m : GroupMember C) (start width : Nat) :
    Option (PLift (Global C fun W => ∃ k : Fin width, m.group.pinVal W 0 (start+k.val)=true)) := do
  let (gate,product) ← KeyValidity.locate m.group.body start width
  if h : 0 < m.group.invocations ∧ KeyValidity.check m.group.body gate start width product = true then
    return ⟨by
      intro pub W sat placed
      exact KeyValidity.sound (C.frameHolds_of_checkedPlacement placed sat m.member h.1) sat.1.2.2.1 h.2⟩
  else none

private def view {C : ChipCircuit} (m : ChipGroup) (hash out operand : Nat) (b : Blind C) :
    Option (PLift (Global C fun W => BlindAt (m.pinVal W 0) hash out operand)) := do
  if h : startWord b.group b.inv = startWord m 0 ∧ b.left = hash ∧ b.cm = out ∧ b.scalarPin = operand ∧ b.base = 1 then
    return ⟨by
      intro pub W sat layout
      have v := b.sound sat layout
      dsimp only at v
      rw [samePins h.1 W,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2] at v
      exact v⟩
  else none

def Result (C : ChipCircuit) (g : RootGroups) :=
  Global C fun W => let w := g.keys.pinVal W 0; Returned w g.pins (spendingKey w)

/-- Bind all four reduced PRFs, the authorization product, both viewing-key
blinds and the shared key hash to the same exported key-frame invocation. -/
def verify {C : ChipCircuit} (g : RootGroups) (m : GroupMember C) (auth : Product C)
    (hash : Hash C) (ext intKey : Blind C) (comp : Body C RecoveryBlake2.check)
    (base : Body C (fun d => Reduction.check d baseModulus)) (scalar : Body C (fun d => Reduction.check d scalarModulus))
    (ix : PortIndex) (sites : Array (Calls × Reducer)) : Option (PLift (Result C g)) := do
  match msg : hash.msg with
  | .note .. => none
  | .keys ak nk =>
    let pins : PLift (ak = 1024 ∧ nk = 2561) ← if h : ak = 1024 ∧ nk = 2561 then some ⟨h⟩ else none
    let p : Pins := ⟨ak,nk,auth.operand,ext.scalarPin,intKey.scalarPin⟩
    let a ← sites[0]?
    let b ← sites[1]?
    let c ← sites[2]?
    let d ← sites[3]?
    let record := keyRecord m.group ak nk p.ext
    let k₀ ← PrfExport.verify comp scalar (by decide) ix (record 0) m.group 0 p.spend a.1.first a.2.retPin a.2.invocation
    let k₁ ← PrfExport.verify comp base (by decide) ix (record 1) m.group 0 p.nk b.1.first b.2.retPin b.2.invocation
    let k₂ ← PrfExport.verify comp scalar (by decide) ix (record 2) m.group 0 p.ext c.1.first c.2.retPin c.2.invocation
    let k₃ ← PrfExport.verify comp scalar (by decide) ix (record 3) m.group 0 p.intKey d.1.first d.2.retPin d.2.invocation
    let ex ← view m.group hash.pin g.pins.externalIvk p.ext ext
    let iv ← view m.group hash.pin g.pins.internalIvk p.intKey intKey
    let nz₀ ← nonzero m ak 510
    let nz₁ ← nonzero m g.pins.externalIvk 255
    let nz₂ ← nonzero m g.pins.internalIvk 255
    if eqs : startWord m.group 0 = startWord g.keys 0 ∧ startWord hash.group hash.inv = startWord m.group 0 ∧
        startWord auth.group auth.inv = startWord m.group 0 ∧ auth.pin = ak ∧ auth.base = 0 ∧ nk = g.pins.nk then
      return ⟨by
        intro pub W sat placed
        dsimp only
        rw [← samePins eqs.1 W]
        have hs := hash.sound sat placed
        dsimp only at hs
        rw [msg,samePins eqs.2.1 W] at hs
        have domain := hash.domain sat placed
        rw [msg,samePins eqs.2.1 W,pins.down.1,pins.down.2] at domain
        have pt := auth.sound sat placed
        dsimp only at pt
        rw [samePins eqs.2.2.1 W,eqs.2.2.2.1,eqs.2.2.2.2.1] at pt
        exact returned p g.pins hash.pin (derive p m.group k₀.down k₁.down k₂.down k₃.down sat placed)
          eqs.2.2.2.2.2 pt hs (by dsimp only [p]; rw [pins.down.1,pins.down.2]; exact domain) (ex.down sat placed) (iv.down sat placed)
          (nz₀.down sat placed) (nz₁.down sat placed) (nz₂.down sat placed)⟩
    else none

end Ironwood.R1CS.Circuit.JoinSplit.KeyDerivation
