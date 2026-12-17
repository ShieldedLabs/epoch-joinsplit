import Rust.Leaf.Funs
import Boundary.Compression.FieldStream
import Mathlib.Tactic.IntervalCases
import Ironwood.Verifier.Query

namespace Ironwood.Verifier.Rust.CompressionWords
open Aeneas Aeneas.Std Result ControlFlow WP
open Ironwood.Verifier.Query
set_option maxHeartbeats 1200000
abbrev Buffer := Aeneas.Std.Array U32 16#usize
abbrev CV := Aeneas.Std.Array U32 8#usize
def pair (lo hi : U32) := lo.val ||| (hi.val <<< 32)
def Matches (w : Buffer) (z : Stream) : Prop :=
  ∀ j : Fin 8, pair (w.val[2*j.val]'(by scalar_tac)) (w.val[2*j.val+1]'(by scalar_tac)) =
    (eight z j).val

-- Little-endian representation of an arbitrary compression reply. This
-- interpretation contains no work test, masking or position selection.
def encode (s : Stream) : Buffer :=
  Array.make 16#usize (List.ofFn fun i : Fin 16 =>
    let x := eight s ⟨i.val/2,by omega⟩
    U32.ofNatCore (if i.val % 2 = 0 then x.val % 2^32 else x.val / 2^32)
      (by change _ < 2^32; split <;> omega))

theorem encoded (s : Stream) : Matches (encode s) s := by
  intro j
  simp only [encode,Array.make_val,List.getElem_ofFn]
  simp only [show 2*j.val/2 = j.val by omega,show (2*j.val+1)/2 = j.val by omega,
    show (2*j.val)%2 = 0 by omega,show (2*j.val+1)%2 ≠ 0 by omega,ite_true,ite_false]
  simp only [pair,U32.ofNatCore_val_eq,Fin.eta]
  rw [Nat.or_comm,← Nat.shiftLeft_add_eq_or_of_lt (Nat.mod_lt _ (by decide : 0 < 2^32)),
    Nat.shiftLeft_eq, Nat.mul_comm, Nat.add_comm, Nat.mod_add_div]

def Chaining (w : CV) (z : Stream) :=
  ∃ buf, Matches buf z ∧ w.val = buf.val.take 8

def cvLimb (cv : CV) (j : Fin 4) : Limb :=
  Fin.ofNat _ (pair (cv.val[2*j.val]'(by scalar_tac)) (cv.val[2*j.val+1]'(by scalar_tac)))

def digest (cv : CV) : DriftLab.FiatShamir.Blake3.Digest :=
  (halves.symm (cvLimb cv 0,cvLimb cv 1), halves.symm (cvLimb cv 2,cvLimb cv 3))

theorem cv_eq {cv : CV} {s : Stream} (h : Chaining cv s) : digest cv = s.1 := by
  obtain ⟨w,hw,take⟩ := h
  have limb (j : Fin 4) : cvLimb cv j = eight s ⟨j.val,by omega⟩ := by
    apply Fin.ext
    simp only [cvLimb,take,List.getElem_take,Fin.val_ofNat]
    rw [hw ⟨j.val,by omega⟩,Nat.mod_eq_of_lt (Fin.isLt _)]
  unfold digest
  rw [limb,limb,limb,limb]
  change (halves.symm (halves s.1.1),halves.symm (halves s.1.2)) = s.1
  simp

end Ironwood.Verifier.Rust.CompressionWords

namespace Ironwood.Verifier.Rust.Framing
open Aeneas Aeneas.Std
open Ironwood.Verifier.Rust.CompressionWords
open Ironwood.Security (Key)
def readBlock (w : Buffer) := Query.eight.symm fun j =>
  Fin.ofNat _ (pair (w.val[2*j.val]'(by scalar_tac)) (w.val[2*j.val+1]'(by scalar_tac)))

abbrev Arguments := CV × Buffer × U64 × U32 × U32

def rawKey (a : Arguments) : Key :=
  (digest a.1, readBlock a.2.1, a.2.2.1.bv, a.2.2.2.1.bv, a.2.2.2.2.bv)

def first (z : Query.Stream) : CV := Array.make 8#usize ((encode z).val.take 8) (by scalar_tac)

theorem digest_first (z : Query.Stream) : digest (first z) = z.1 :=
  cv_eq ⟨encode z,encoded z,rfl⟩


theorem read_encode (s : Query.Stream) : readBlock (encode s) = s := by
  apply Query.eight.injective
  rw [readBlock,Equiv.apply_symm_apply]
  funext j
  apply Fin.ext
  simp only [Fin.ofNat,encoded s j,Nat.mod_eq_of_lt (Fin.isLt _)]
end Ironwood.Verifier.Rust.Framing
