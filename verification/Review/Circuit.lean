import Review.R1CS
import Security.Opening

/-! The bridge between generic binary R1CS and the JoinSplit specification. -/
namespace Review
open Ironwood.Security RecoveryJoinSplit

/-- The 64-bit integer one, then the statement bytes, low bit first. -/
def publicInput (x : Public) (j : Fin (64 + 200 * 8)) : Bool :=
  if j.val < 64 then decide (j.val = 0)
  else
    let i := j.val - 64
    (x[i / 8]'(by omega)).toBitVec.getLsbD (i % 8)

structure CheckedCircuit where
  key : R1CS (64 + 200 * 8)
  decode : key.Witness → Transfer
  -- Every satisfying witness opens the same public statement.
  sound : ∀ x w, key.Satisfies (publicInput x) w → Opens x (decode w)
  -- Every valid transfer has a witness that decodes back to that transfer.
  complete : ∀ x t, Opens x t → ∃ w, key.Satisfies (publicInput x) w ∧ decode w = t

end Review
