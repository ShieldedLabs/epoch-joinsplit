module

public import Ironwood.Commitment.Tree

/-! A fixed root can be decoded from the final history. Equality includes
unopened positions. In particular, later queries cannot fill an erasure. -/

@[expose] public section
noncomputable section
namespace Ironwood.Commitment
open DriftLab FiatShamir.Blake3

variable {h l : History} {iv d : Digest}

theorem Fixed.blocks_eq (fixed : Fixed h l d) (ok : Safe iv l) (cut : h <+: l)
    (flags : ℕ → Bool → BitVec 32) (start : Digest) (counter : BitVec 64)
    (n : ℕ) (last : Bool) :
    Blocks.read flags start counter h n last d = Blocks.read flags start counter l n last d := by
  induction n generalizing d last with
  | zero => rfl
  | succ n ih =>
    rw [Blocks.read, Blocks.read, ← fixed.producer_eq ok cut]
    cases read : producer h d with
    | none => rfl
    | some k =>
      obtain ⟨cv,b,ctr,len,tag⟩ := k
      have prev := ih (last := false) (ok.follow cut read cv (.inl rfl))
      simp [prev]

theorem Fixed.extract_eq {α : Type} (fixed : Fixed h l d) (ok : Safe iv l) (cut : h <+: l)
    (s : Layout α) (n base i : ℕ) :
    extract s h n d base i = extract s l n d base i := by
  induction n generalizing d base with
  | zero =>
    simp only [extract, Layout.read, fixed.blocks_eq ok cut]
  | succ n ih =>
    rw [extract, extract, ← fixed.producer_eq ok cut]
    cases read : producer h d with
    | none => rfl
    | some k =>
      obtain ⟨cv,⟨a,b⟩,ctr,len,tag⟩ := k
      have left := ih (ok.follow cut read a (.inr (.inl rfl)))
      have right := ih (ok.follow cut read b (.inr (.inr rfl)))
      simp [left, right]

end Ironwood.Commitment
