module
public import Rust.Leaf.Types
public import Ironwood.Commitment.Layout

@[expose] public section
noncomputable section
open Aeneas.Std Result
open Ironwood.Commitment Ironwood.Inner

/-- Semantics of the 64 by 64 carryless multiply primitive. This is the
only multiplication assumed by the scalar inversion path. -/
def core.core_arch.aarch64.neon.generated.vmull_p64 (a b : U64) : Result U128 :=
  ok ⟨BitVec.ofNat 128 (clmulNat a.val b.val)⟩

namespace epoch_joinsplit.field.gf128
namespace F128

def Insts.CoreCloneClone.clone (x : F128) : Result F128 := ok x
def ZERO : Result F128 := ok 0
def ONE : Result F128 := ok 1
def to_neon (x : F128) : Result (BitVec 128) := ok (LaneCodec.bits x)
def from_neon (x : BitVec 128) : Result F128 := ok (LaneCodec.bits.symm x)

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

/- Instruction semantics for little-endian AArch64. Each table index is a
byte. Out-of-range indices contribute zero, as in TBL with one register. -/
namespace Ironwood.Neon
abbrev V := BitVec 128
abbrev Lane := BitVec 64

def low (x : V) : Lane := x.extractLsb' 0 64
def high (x : V) : Lane := x.extractLsb' 64 64
def lanes (f : Lane → Lane) (x : V) : V := f (high x) ++ f (low x)
def ext (n : I32) (x y : V) : Result V :=
  if n.val = 1 then ok (low y ++ high x)
  else if n.val = 0 then ok x else fail .panic

def lookup (t : V) (i : BitVec 8) : BitVec 8 :=
  if i.toNat < 16 then t.extractLsb' (8 * i.toNat) 8 else 0

def tableLane (t : V) (x : Lane) : Lane :=
  let byte := fun i => lookup t (x.extractLsb' (8*i) 8)
  byte 7 ++ byte 6 ++ byte 5 ++ byte 4 ++ byte 3 ++ byte 2 ++ byte 1 ++ byte 0

end Ironwood.Neon

open Ironwood.Neon
namespace core.core_arch.arm_shared.neon.generated
def vreinterpretq_u32_p64 (x : V) := ok x
def vreinterpretq_u64_u8 (x : V) := ok x
def vreinterpretq_u8_u64 (x : V) := ok x
def vreinterpretq_u8_p128 (x : U128) := ok x.bv
def vreinterpretq_u64_p128 (x : U128) := ok x.bv
def vreinterpretq_p64_p128 (x : U128) := ok x.bv
def vaddq_p64 (x y : V) := ok (x ^^^ y)
def veorq_u64 (x y : V) := ok (x ^^^ y)
def vcreate_u64 (x : U64) := ok x.bv
def vcombine_u64 (lo hi : Lane) := ok (hi ++ lo)
def vdupq_n_u64 (x : U64) := ok (x.bv ++ x.bv)
def vextq_u64 := ext
def vgetq_lane_p64 (n : I32) (x : V) : Result U64 :=
  if n.val = 0 then ok ⟨low x⟩ else if n.val = 1 then ok ⟨high x⟩ else fail .panic
def vshlq_n_u64 (n : I32) (x : V) := ok (lanes (· <<< n.val.toNat) x)
def vshrq_n_u64 (n : I32) (x : V) := ok (lanes (· >>> n.val.toNat) x)
end core.core_arch.arm_shared.neon.generated

namespace core.core_arch.aarch64.neon.generated
def larger (x y : BitVec 32) := if x.toNat ≤ y.toNat then y else x
def vmaxvq_u32 (x : V) : Result U32 :=
  ok ⟨larger (larger (x.extractLsb' 0 32) (x.extractLsb' 32 32))
          (larger (x.extractLsb' 64 32) (x.extractLsb' 96 32))⟩

def vreinterpretq_p64_u64 (x : V) := ok x
def vreinterpretq_u64_p64 (x : V) := ok x
def vextq_p64 := ext
def veor3q_u64 (x y z : V) := ok (x ^^^ y ^^^ z)
def vzip1q_u64 (x y : V) := ok (low y ++ low x)
def vzip2q_u64 (x y : V) := ok (high y ++ high x)
def vmull_high_p64 (x y : V) := vmull_p64 ⟨high x⟩ ⟨high y⟩
def vqtbl1q_u8 (t x : V) := ok (lanes (tableLane t) x)
end core.core_arch.aarch64.neon.generated
