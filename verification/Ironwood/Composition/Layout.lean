module
public import Ironwood.Composition.Bridge
import Mathlib.Tactic.Linarith

/-! The application sees a single table. The layout supplies addresses,
never a separate opening for the pads, helpers or mask. Public packed
words are restored from the instance. Unused private words read as zero. -/
@[expose] public section
noncomputable section
namespace Ironwood.Composition
open DriftLab Binary R1CS Ironwood.Inner
open scoped Classical

abbrev Slot := Bits 4 × Bits 16
abbrev Claim := Binary.Sum GF128 16 4

structure Layout where
  privateAt : Fin N → Option Slot
  pads : Scalars Slot 21
  r : Slot
  s : Slot
  c : Slot

def get (t : Word) (i : Slot) := t i.1 i.2

def gather {X Y : Type} (f : X → Y) : (n : ℕ) → Messages X n → Messages Y n
  | 0,_ => ()
  | n+1,(x,xs) => (f x,gather f n xs)

namespace Layout
variable (L : Layout) (I : Circuit) (t : Word)

/-- Witness reconstruction uses only the private word addresses. -/
def restore (atWord : Fin N → Option Slot) (publicBits : Bits (N*128)) (t : Word) : Packed := fun i =>
  if i.val < 13 then Frobenius.pack gf128TraceBasis publicBits i
  else (atWord i).elim 0 (get t)

def words : Packed := restore L.privateAt (I.publicBits ()) t

def readPads : Pads where
  skip i := get t (L.pads.skip i)
  rounds := gather (Prod.map (get t) (get t)) 21 L.pads.rounds
  a := get t L.pads.a
  b := get t L.pads.b
  frob := gather (get t) 7 L.pads.frob

def opening : Opening where
  words := L.words I t
  pads := L.readPads t
  r := get t L.r
  s := get t L.s
  c := get t L.c
  mask := fun weights => ∑ i, ∑ j, weights i j * t i j

theorem prefixBit (j : Fin (N*128)) (hj : j.val < 13*128) :
    bits (L.words I t) j = I.publicBits () j := by
  have e := congrFun (Frobenius.unpack_pack gf128TraceBasis (I.publicBits ())) j
  apply Eq.trans _ e
  obtain ⟨⟨u,i⟩,rfl⟩ := finProdFinEquiv.surjective j
  have hu : u.val < 13 := by
    change i.val + 128 * u.val < 13*128 at hj
    omega
  simp only [bits,Frobenius.unpack,Equiv.symm_apply_apply,words,restore,ite_eq_left hu]

structure Public (I : Circuit) : Prop where
  length : I.lastPublic.val + 1 = 13*128
  affine : I.publicBits () ⟨0,by decide⟩ = true

theorem publicHolds (h : Public I) :
    R1CS.publicHolds I () (bits (L.opening I t).words) := by
  constructor
  · exact (L.prefixBit I t ⟨0,by decide⟩ (by decide)).trans h.affine
  · intro j hj
    apply L.prefixBit I t
    exact lt_of_le_of_lt hj (show I.lastPublic.val < 13*128 by rw [← h.length]; exact Nat.lt_succ_self _)

end Layout
end Ironwood.Composition
