module
public import Rust.Leaf.Types
public import Ironwood.Commitment.Layout

@[expose] public section
noncomputable section
open Aeneas.Std Result
open Ironwood.Commitment Ironwood.Inner

namespace epoch_joinsplit.field.gf128
namespace F128
def Insts.CoreCloneClone.clone (x : F128) : Result F128 := ok x
def ZERO : Result F128 := ok 0
end F128
end epoch_joinsplit.field.gf128

/-- Model only the two-limb transmute used by the extracted F128 constructor.
A different input or result type requires its own layout justification. -/
class FromLimbPair (α : Type) where
  pack : U64 → U64 → α

instance : FromLimbPair epoch_joinsplit.field.gf128.F128 where
  pack lo hi := LaneCodec.bits.symm (hi.bv ++ lo.bv)

def core.intrinsics.transmute (α : Type) [FromLimbPair α]
    (words : Aeneas.Std.Array U64 2#usize) : Result α :=
  match words.val with
  | [lo,hi] => ok (FromLimbPair.pack lo hi)
  | _ => fail .panic
