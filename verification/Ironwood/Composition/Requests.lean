module
public import Ironwood.Inner.Knowledge

/-! The public experiment. A masked request describes how to read the
same trial at each possible pad. The answer space and price cannot depend
on which pad the extractor will use. -/
@[expose] public section
noncomputable section
namespace Ironwood.Composition
open DriftLab Ironwood.Inner
open scoped Classical

-- IWK1 has word, packet and port logarithms 21, 21 and 17.
abbrev Word := Binary.Table GF128 16 4
abbrev N := 2^20
abbrev Circuit := R1CS.Instance Unit (N*128) (7+10) 4
abbrev Packed := Frobenius.Words GF128 N
abbrev Pads := Scalars GF128 21
abbrev Coins := Challenges GF128 21
abbrev work : Work := { target128 with init := 5 }
abbrev closed (_ : Empty) := Unit
abbrev Request := Query Unit GF128 Empty N 10 4 × Attempts.Label
abbrev Trial (i : Request) := Raw work closed i
abbrev fee (i : Request) := price work closed i

structure Masked where
  publicKey : Request
  clear : Pads → Request
  read : ∀ p, Trial publicKey ≃ Trial (clear p)
  same : ∀ p, fee (clear p) = fee publicKey

abbrev Draw (i : Masked) := Trial i.publicKey

/-- The coefficients and masked messages are fixed before u. -/
structure Plan where
  coeff : Packed
  coins : Coins
  cipher : Pads
  /-- The raw family at which u is requested. Distinguishes histories
  with equal algebraic data but different successful nonces. -/
  origin : Attempts.Label

structure Response where
  plan : Plan
  u : GF128
  x : GF128
  y : GF128

structure Batch where
  response : Response
  a : GF128
  d : GF128
  /-- Soundness allows arbitrary public coefficients fixed before the α trial.
  Privacy separately models their uniform draw on the marked slots. -/
  weights : Word
  mu : GF128

inductive Key where
  | respond (plan : Plan)
  | mix (response : Response)
  /-- The mask trial may be requested with only weight counter zero
  visible. The simulator needs the whole array privately at first touch. -/
  | weights (origin : Attempts.Label)
  | mask (batch : Batch) (nonce : UInt32)

abbrev Answer : Key → Type
  | .respond _ => GF128
  | .mix _ => GF128 × GF128
  | .weights _ => Fin 2696 → GF128
  | .mask .. => Fin 256 × GF128

instance (k : Key) : Fintype (Answer k) := by cases k <;> simp only [Answer] <;> infer_instance
instance (k : Key) : Nonempty (Answer k) := by cases k <;> simp only [Answer] <;> infer_instance

end Ironwood.Composition
