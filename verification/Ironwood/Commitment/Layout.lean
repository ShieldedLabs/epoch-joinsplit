module

public import Ironwood.Commitment.Binding
public import Ironwood.Outer.Profile
public import Mathlib.Data.BitVec
import Mathlib.Tactic.FinCases

/-! RSM3 uses little-endian lane indices and consecutive groups of four
field elements in the same quadratic basis as the inner proof. -/

@[expose] public section
noncomputable section
namespace Ironwood.Commitment.LaneCodec
open DriftLab Binary FiatShamir.Blake3 Ironwood.Outer Ironwood.Inner

def iv : Digest :=
  (0xA54FF53A3C6EF372BB67AE856A09E667, 0x5BE0CD191F83D9AB9B05688C510E527F)

def quad : (Fin 4 → Word) ≃ Block where
  toFun f := ((f 0, f 1), (f 2, f 3))
  invFun b := ![b.1.1, b.1.2, b.2.1, b.2.2]
  left_inv f := by funext i; fin_cases i <;> rfl
  right_inv _ := rfl

/-- Coefficients of 1 and Y, each encoded by the coding library's word bijection. -/
def halves : GF128 ≃ (Fin 2 → Fin (2^64)) :=
  let dim : gf128QuadPowerBasis.dim = 2 := by
    rw [gf128QuadPowerBasis, AdjoinRoot.powerBasis_dim, monbijouQuadPoly_monic_and_deg.2]
  gf128QuadPowerBasis.basis.equivFun.toEquiv.trans
    ((finCongr dim).arrowCongr Ironwood.Coding.First.wordEquiv.symm)

/-- The constant coefficient occupies the low 64 bits. -/
def bits : GF128 ≃ Word :=
  halves.trans ((finTwoArrowEquiv _).trans ((Equiv.prodComm _ _).trans
    (finProdFinEquiv.trans (BitVec.equivFin (m := 128)).symm.toEquiv)))

theorem bits_value (x : GF128) :
    (bits x).toNat = (halves x 0).val + 2^64 * (halves x 1).val := rfl

def layout (id : BitVec 16) (b n : ℕ) (width : 2^b = n*4) : Layout (Cube b GF128) where
  iv := iv
  stage := id
  blocks := n
  pack :=
    let lane := (Ironwood.Coding.index b).trans ((finCongr width).trans finProdFinEquiv.symm)
    (lane.arrowCongr bits).trans ((Equiv.curry _ _ _).trans (Equiv.piCongrRight fun _ => quad))

def first : Layout (Cube First.shape.depth GF128) := layout 0 4 4 rfl
def second : Layout (Cube Second.shape.depth GF128) := layout 1 4 4 rfl
def third : Layout (Cube Third.shape.depth GF128) := layout 2 5 8 rfl

/-- Each word uses its own cut, even when all three share one raw log. -/
def words (l : History) (a b c : Digest) :
    First.schedule.Word GF128 × Second.schedule.Word GF128 × Third.schedule.Word GF128 :=
  ((snapshot l a).word first First.logN,
   (snapshot l b).word second Second.logN,
   (snapshot l c).word third Third.logN)

end Ironwood.Commitment.LaneCodec
