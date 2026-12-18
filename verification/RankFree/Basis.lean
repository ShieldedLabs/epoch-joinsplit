import Ironwood.Outer.Shear
import Ironwood.Online.Setup

/-! The two RSM4 encoders and the identity at the final stage.
The schedule determines the taps. Neither the verifier nor the extractor
needs the privacy proof which justifies this choice. -/
noncomputable section
namespace Review.LinkShear
open Ironwood Outer

/-- Enumerate the unreserved lanes by increasing degree, starting just
above the successor's interpolation prefix. Use the odd member of each
pair. This is the indexing rule of `Encoder::taps` in Rust. -/
def sourceIndex (next : Schedule) (j : ℕ) : ℕ :=
  let width := 2 ^ next.shape.depth / 2
  let lanes := width - 3
  2 * (width * (next.queries + j / lanes) + j % lanes) + 1

def following (s next : Schedule)
    (fits : ∀ j : Fin s.queries, s.queries ≤ sourceIndex next j ∧
      sourceIndex next j < 2^s.shape.m) : Shear.Taps s where
  atQuery j := ⟨_, (fits j).2⟩
  above j := (fits j).1

def primaryTaps := following First.schedule Second.schedule (by decide +kernel)
def secondaryTaps := following Second.schedule Third.schedule (by decide +kernel)

def setup (z : Inner.GF128) : Online.Setup :=
  ⟨Shear.code primaryTaps z RS.primary, Shear.code secondaryTaps z RS.secondary⟩

theorem valid (z : Inner.GF128) : Online.Valid (setup z) := Online.Setup.valid _

theorem standard : setup 0 = Online.Setup.standard := by
  simp only [setup, Shear.code_zero, Online.Setup.standard]

end Review.LinkShear
