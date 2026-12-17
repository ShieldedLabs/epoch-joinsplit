module
public import Rust.Leaf.Funs

@[expose] public section
noncomputable section
namespace Ironwood.Verifier.Rust.Native
open Aeneas Aeneas.Std Result ControlFlow WP
open epoch_joinsplit.field.gf128
open Ironwood.Inner Ironwood.Commitment
open scoped Classical
set_option maxHeartbeats 2000000

theorem new_eq (lo hi : U64) : F128.new lo hi = ok (LaneCodec.bits.symm (hi.bv ++ lo.bv)) := by
  simp [F128.new,core.intrinsics.transmute,Aeneas.Std.Array.make]
  rfl

end Ironwood.Verifier.Rust.Native
