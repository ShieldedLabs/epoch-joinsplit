import Proofs.Curve.VariableBase.Split.Integer

/-! Positive and negative integer accumulations in jsSplit determine the
four signed sub-scalars used by the tuned variable-base multiplier. -/
namespace Ironwood.R1CS.Circuit.JoinSplit.VariableBase.FourSplit
open BinaryWords Integer FourInteger PackedAdder PointFrame
open PoseidonProof (natAt)
open RecoveryJoinSplit.PallasGroup.ScalarSplit (coefficient)
set_option maxRecDepth 8192
set_option exponentiation.threshold 1024

def p := Pallas.scalarModulus
def offset := 2^65-1
def part (w : Nat → Bool) (pin : Nat) : Int := 2*(digits w pin 65:Int)-(offset:Int)-(w (pin+65)).toNat

def plus (b : ChipBody) (s : Cursor) (x y : Bus) : Option (BabaiSplit.Added b x y) := do
  let maxWidth := max x.size y.size
  let n := maxWidth+1
  let ⟨z,ok⟩ ← (BinaryWords.add b s n (window x 0 n) (window y 0 n)).attach
  return ⟨z,by
    intro w sat one
    have hx : value w x<2^maxWidth := (value_lt w x).trans_le (Nat.pow_le_pow_right (by decide) (le_max_left x.size y.size))
    have hy : value w y<2^maxWidth := (value_lt w y).trans_le (Nat.pow_le_pow_right (by decide) (le_max_right x.size y.size))
    have lim : 2^maxWidth≤2^n := by dsimp [n];rw [Nat.pow_succ];omega
    rw [(add_sound ok sat one).1,window_value,window_value,Nat.pow_zero,Nat.div_one,Nat.div_one,
      Nat.mod_eq_of_lt (hx.trans_le lim),Nat.mod_eq_of_lt (hy.trans_le lim),Nat.mod_eq_of_lt]
    dsimp [n];rw [Nat.pow_succ]; omega⟩

def shift (x : Bus) (n : Nat) := window #[] 0 n ++ x

theorem shiftValue (w : Nat → Bool) (x : Bus) (n : Nat) : value w (shift x n)=2^n*value w x := by
  simp [shift,append_value,window_value]

private theorem pinValue (w : Nat → Bool) (pin : Nat) : unsigned w pin 255=natAt w pin := by
  rw [unsigned,pins_value];rfl

def posValue (w : Nat → Bool) (m : Nat) :=
  2*digits w 256 65+2*lambda*digits w 322 65 + 2^65*natAt w 1 +
    natAt w 1*(w 453).toNat + 2^65*m + m*(w 519).toNat

def negValue (w : Nat → Bool) (m : Nat) :=
  offset*(1+lambda)+(w 321).toNat+lambda*(w 387).toNat+natAt w 1+m+
    2*(natAt w 1*digits w 388 65)+2*(m*digits w 454 65)

structure Sides (b : ChipBody) where
  after : Cursor
  pos : Bus
  neg : Bus
  positive : ∀ w, b.LocalHolds w → w 0=true → value w pos=posValue w ((lambda*natAt w 1)%p)
  negative : ∀ w, b.LocalHolds w → w 0=true → value w neg=negValue w ((lambda*natAt w 1)%p)

attribute [local irreducible] value digits FourInteger.coefficient unsigned natAt Canonical.value

private theorem lambdaFull : FourInteger.coefficient lambda 251=lambda := coefficient_full _ _ (by decide)

def sides (b : ChipBody) : Option (Sides b) := do
  let k := pins 1 255
  let mprod ← constMul b ⟨0,520⟩ k lambda 251
  let m ← reduce b mprod.after mprod.bus
  let mb := pins m.remPin 255
  let hi ← multiple b m.after (2*lambda) 256 322 (by decide) 65
  let gk ← gated b hi.after 1 255 453
  let gm ← gated b gk.after m.remPin 255 519
  let a ← plus b gm.after (shift (pins 256 65) 1) hi.bus
  let c ← plus b a.after a.bus (shift k 65)
  let d ← plus b c.after c.bus gk.bus
  let e ← plus b d.after d.bus (shift mb 65)
  let f ← plus b e.after e.bus gm.bus
  let km ← FourInteger.mul b f.after 1 255 388 65
  let mm ← FourInteger.mul b km.after m.remPin 255 454 65
  let off := offset*(1+lambda)
  let u ← plus b mm.after (mask off 316 0) #[#[321]]
  let v ← plus b u.after u.bus (mask lambda 255 387)
  let x ← plus b v.after v.bus k
  let y ← plus b x.after x.bus mb
  let z ← plus b y.after y.bus (shift km.bus 1)
  let endNeg ← plus b z.after z.bus (shift mm.bus 1)
  have residue (w : Nat → Bool) (sat : b.LocalHolds w) (one : w 0=true) :
      value w mb = (lambda*natAt w 1)%p := by
    have scaled : value w mprod.bus=lambda*value w k :=
      (mprod.meaning w sat one).trans (congrArg (·*value w k) lambdaFull)
    have red := m.meaning w sat one
    have input : value w k=natAt w 1 := by simpa only [unsigned] using pinValue w 1
    have output : value w mb=natAt w m.remPin := by simpa only [unsigned] using pinValue w m.remPin
    rw [output,red,scaled,input]
    rfl
  return ⟨endNeg.after,f.bus,endNeg.bus,by
    intro w sat one
    have input : value w k=natAt w 1 := by simpa only [unsigned] using pinValue w 1
    have mr : unsigned w m.remPin 255 = value w mb := by unfold unsigned; rfl
    simp only [f.meaning w sat one,e.meaning w sat one,d.meaning w sat one,c.meaning w sat one,a.meaning w sat one,
      hi.meaning w sat one,gk.meaning w sat one,gm.meaning w sat one,shiftValue,mr,input,
      residue w sat one,←prefixValue w 256 65,pinValue,posValue,Nat.pow_one],by
    intro w sat one
    have input : value w k=natAt w 1 := by simpa only [unsigned] using pinValue w 1
    have mr : unsigned w m.remPin 255 = value w mb := by unfold unsigned; rfl
    have sign : value w #[#[321]]=(w 321).toNat := singleton_value w [321] |>.trans (by simp [parity])
    simp only [endNeg.meaning w sat one,z.meaning w sat one,y.meaning w sat one,x.meaning w sat one,v.meaning w sat one,
      u.meaning w sat one,shiftValue,km.meaning w sat one,mm.meaning w sat one,sign,
      maskValue w off 316 0 (by decide +revert),maskValue w lambda 255 387 (by decide),one,
      Bool.toNat_true,Nat.mul_one,mr,input,residue w sat one,pinValue,negValue,off,Nat.pow_one]⟩

end Ironwood.R1CS.Circuit.JoinSplit.VariableBase.FourSplit
