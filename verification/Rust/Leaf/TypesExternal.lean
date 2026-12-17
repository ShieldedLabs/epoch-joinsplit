module
public import Aeneas
public import Ironwood.Inner.Tower

/-! The leaf proof abstracts Rust field elements by their mathematical values.
This is the boundary at which the native arithmetic must be justified. -/
@[expose] public section
namespace epoch_joinsplit.field.gf128
abbrev F128 := Ironwood.Inner.GF128
end epoch_joinsplit.field.gf128

-- Reinterpretation between these register types preserves all 128 bits.
namespace core.core_arch.arm_shared.neon
abbrev uint32x4_t := BitVec 128
abbrev uint64x1_t := BitVec 64
abbrev uint64x2_t := BitVec 128
abbrev poly64x2_t := BitVec 128
abbrev uint8x16_t := BitVec 128
end core.core_arch.arm_shared.neon

-- Each copy batch has a prover cache. The verifier works for any
-- contents and never reads or initializes it.
abbrev std.sync.once_lock.OnceLock (T : Type) := Option T
