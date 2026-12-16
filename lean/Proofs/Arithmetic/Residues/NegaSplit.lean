import Proofs.Arithmetic.Residues.Leaf.Accumulator
import Proofs.Arithmetic.Residues.Split

namespace Ironwood.R1CS.Circuit.JoinSplit.ResidueIdentity
open PackedAdder PastaResidues ResidueCompress

def rawBus (p n : Nat) : Bus := Array.ofFn fun i : Fin n => Form.pin (p+i.val)

/-- A contiguous bit word with a signed integer coefficient. -/
def rawTerms (c : Int) (p : Nat) : Nat → Poly
  | 0 => []
  | n+1 => (.pin (p+n),c*2^n) :: rawTerms c p n

theorem rawTerms_eval (c : Int) (w : Nat → Bool) (p n : Nat) :
    eval w (rawTerms c p n) = c*(ResidueSplit.word w p n : Int) := by
  simp only [ResidueSplit.word,←weighted_decode]
  induction n with
  | zero => simp [rawTerms,weighted,eval]
  | succ n ih =>
    change c*2^n*boolean (w (p+n))+eval w (rawTerms c p n) = _
    rw [ih]
    simp only [weighted,Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,consecutive,parity,Bool.xor_false,boolean]
    ring

def negaSplit (body : ChipBody) (e p r k : Nat) : Bool :=
  let acc := ((Acc.new k .nega).word (rawBus p (2*k)) 0).word (rawBus r (k+1)) 0 true
  match replay 128 acc ⟨e,r+k+1,#[]⟩ with
  | none => false
  | some s => certifies body (2^k+1) (rawTerms 1 p (2*k) ++ rawTerms (-1) r (k+1)) s

theorem negaSplit_sound {body : ChipBody} {e p r k : Nat} (ok : negaSplit body e p r k)
    {w : Nat → Bool} (one : w 0=true) (sat : body.LocalHolds w) : Nat.ModEq (2^k+1)
      (ResidueSplit.word w p (2*k)) (ResidueSplit.word w r (k+1)) := by
  unfold negaSplit at ok
  dsimp only at ok
  split at ok
  · contradiction
  · rename_i s h
    have d := certifies_sound (s := s) ok one sat
    rw [append,rawTerms_eval,rawTerms_eval,one_mul,neg_one_mul] at d
    apply Nat.ModEq.symm
    rw [Nat.modEq_iff_dvd]
    simpa [sub_eq_add_neg] using d

end Ironwood.R1CS.Circuit.JoinSplit.ResidueIdentity
