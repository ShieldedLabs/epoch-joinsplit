import Drift.Data.Bytes
import Spec.RecoveryJoinSplit

/-! The output wires of the extractor. Bits in each integer and byte
are little endian. A coordinate pair (0,0) encodes the identity. -/
namespace Review.Payload
open RecoveryJoinSplit HashBased
local instance : NeZero baseModulus := ⟨by decide⟩

open Drift.Data (Bits pack packBytes)
abbrev Block := Fin 32 → Bits 8
abbrev XY := Bits 255 × Bits 255
abbrev Note := XY × Block × Bits 64
abbrev Spent := Note × Bool × Bits 255 × Bits 32 × (Fin 32 → Block)
abbrev Created := Note × XY
abbrev Data := Block × (Fin 2 → Spent) × (Fin 2 → Created)

def coord (v : Bits 255) := baseFromNat (pack v).toNat
def point (v : XY) : Point :=
  let (x,y) := (coord v.1,coord v.2)
  -- The all-zero coordinate pair represents the group identity.
  if x = 0 ∧ y = 0 then .identity else .affine x y
def note (a : Note) : Opening := ⟨point a.1,packBytes a.2.1,pack a.2.2⟩
def input : Spent → Input
  | (a,internal,rho,pos,path) => ⟨⟨note a,internal,coord rho⟩,pack pos,fun i => packBytes (path i)⟩
def unpack (v : Data) : Transfer :=
  -- Read the spending key, two spent notes with paths and two new notes.
  ⟨packBytes v.1,fun i => input (v.2.1 i),fun i => ⟨note (v.2.2 i).1,point (v.2.2 i).2⟩⟩

end Review.Payload
