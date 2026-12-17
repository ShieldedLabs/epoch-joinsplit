module
public import Aeneas
public import Ironwood.Inner.Tower

/-! The leaf proof abstracts Rust field elements by their mathematical values.
This is the boundary at which the native arithmetic must be justified. -/
@[expose] public section
namespace epoch_joinsplit.field.gf128
abbrev F128 := Ironwood.Inner.GF128
end epoch_joinsplit.field.gf128
