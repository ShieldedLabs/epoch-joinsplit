import Rust.Leaf.Proof
import Rust.Accumulator
import Rust.Folding
import Rust.Subfield
import Checks

open Ironwood.Verifier
#check Rust.Native.portable
#check Rust.Native.inv_eq
#check Rust.Native.reduce_pair
#check Rust.Native.tower_mul
#check Rust.Native.mul_gf64
#check Rust.Native.butterfly
#check Rust.Native.radix4
#check Rust.Native.prepare
#check Rust.Native.pre_mul
#check Rust.Native.layer_into
#check Rust.Native.layer_prefix
#check Rust.Native.dot_eq
#check Rust.Native.terminal_dot
#check Rust.Native.skip_claim
#check Rust.restore_eq
#check Rust.projects

run_cmd auditAxioms [
  ``Rust.Native.portable, ``Rust.Native.reduce_eq, ``Rust.Native.mul_x_eq, ``Rust.Native.mul_eq,
  ``Rust.Native.terms_eq, ``Rust.Native.reduce_pair, ``Rust.Native.xor_eq, ``Rust.Native.tower_mul,
  ``Rust.Native.from_gf64, ``Rust.Native.twiddle_new, ``Rust.Native.reducer_new,
  ``Rust.Native.mul_unred, ``Rust.Native.add_unred, ``Rust.Native.reduce_gf64,
  ``Rust.Native.xor_reduce, ``Rust.Native.mul_gf64, ``Rust.Native.butterfly, ``Rust.Native.radix4,
  ``Rust.Native.new_eq, ``Rust.Native.prepare, ``Rust.Native.pre_mul,
  ``Rust.Native.pre_fold, ``Rust.Native.pair_fold, ``Rust.Native.chunk, ``Rust.Native.tile,
  ``Rust.Native.layer_into, ``Rust.Native.layer_prefix,
  ``Rust.Native.empty, ``Rust.Native.mac, ``Rust.Native.mac_fixed, ``Rust.Native.merge,
  ``Rust.Native.finish, ``Rust.Native.dot_eq, ``Rust.Native.dot_mismatch,
  ``Rust.Native.terminal_dot, ``Rust.Native.skip_claim,
  ``Rust.Native.inv64, ``Rust.Native.inv_eq, ``Rust.inverse,
  ``Rust.restore_eq, ``Rust.projects]
