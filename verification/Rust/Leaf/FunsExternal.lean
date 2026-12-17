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

/- Semantics for the Rust standard library's option propagation and
zero-copy division of a slice into full arrays and a trailing slice. -/
def core.option.Option.Insts.CoreOpsTry_traitTry.branch {T : Type _} :
    Option T → Result (core.ops.control_flow.ControlFlow (Option Never) T)
  | some x => ok (.Continue x)
  | none => ok (.Break none)

def core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual
    (T : Type _) (_ : Option Never) : Result (Option T) := ok none

def core.slice.Slice.as_chunks {T : Type _} (n : Usize) (s : Slice T) :
    Result (Slice (Aeneas.Std.Array T n) × Slice T) :=
  if n.val = 0 then fail .panic else
    let count := s.val.length / n.val
    let chunk := fun i : Fin count =>
      Aeneas.Std.Array.make n ((s.val.drop (i.val*n.val)).take n.val) (by
        have bound : (i.val+1)*n.val ≤ s.val.length :=
          (Nat.mul_le_mul_right n.val i.isLt).trans (Nat.div_mul_le_self _ _)
        rw [Nat.succ_mul] at bound
        rw [List.length_take,List.length_drop,min_eq_left (by omega)])
    let blocks := Slice.from (List.ofFn chunk)
      (by rw [List.length_ofFn]; exact (Nat.div_le_self _ _).trans s.property)
    let tail := Slice.from (s.val.drop (count*n.val))
      (by rw [List.length_drop]; exact (Nat.sub_le _ _).trans s.property)
    ok (blocks,tail)

def core.slice.Slice.split_first {T : Type _} (s : Slice T) :
    Result (Option (T × Slice T)) :=
  match h : s.val with
  | [] => ok none
  | x :: xs => ok (some (x,Slice.from xs (by have := s.property; rw [h,List.length_cons] at this; omega)))

-- The allocator is erased. As in Aeneas's Vec.push, the model checks
-- the length bound and abstracts from allocation failure.
def alloc.vec.Vec.remove {T : Type _} (_ : Type _) (v : alloc.vec.Vec T) (i : Usize) :
    Result (T × alloc.vec.Vec T) :=
  if h : i.val < v.val.length then
    ok (v.val[i.val], .from (v.val.eraseIdx i.val) (by
      rw [List.length_eraseIdx_of_lt h]
      exact (Nat.sub_le _ _).trans v.property))
  else fail .panic

def alloc.vec.Vec.append {T : Type _} (_ : Type _) (x y : alloc.vec.Vec T) :
    Result (alloc.vec.Vec T × alloc.vec.Vec T) :=
  if h : x.val.length + y.val.length ≤ Usize.max then
    ok (.from (x.val ++ y.val) (by rw [List.length_append]; exact h), .new T)
  else fail .maximumSizeExceeded

def alloc.vec.Vec.truncate {T : Type _} (_ : Type _) (v : alloc.vec.Vec T) (len : Usize) :
    Result (alloc.vec.Vec T) :=
  ok (.from (v.val.take len.val) (by
    rw [List.length_take]
    exact (min_le_right _ _).trans v.property))
