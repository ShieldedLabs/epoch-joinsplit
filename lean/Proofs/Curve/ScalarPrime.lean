import Spec.Recovery.Primitives
import Mathlib.Tactic.Primality

/-! Primality certificate for the Pallas scalar modulus. -/
namespace RecoveryJoinSplit.PallasGroup
set_option maxHeartbeats 4000000 in
theorem scalarPrime : Nat.Prime scalarModulus := by
  unfold scalarModulus
  primality (cert := .witnesses [
    .lucas { root := 5, primeFactors := [2, 3, 1709, 24859, 1690502597179744445941507, 10427374428728808478656897599072717] },
    .lucas { root := 3, primeFactors := [2, 7, 61] },
    .lucas { root := 2, primeFactors := [2, 3, 1381] },
    .lucas { root := 2, primeFactors := [2, 3, 5, 23] },
    .lucas { root := 2, primeFactors := [2, 3, 13, 4129989133, 5247740253619] },
    .lucas { root := 5, primeFactors := [2, 3, 359, 958679] },
    .lucas { root := 7, primeFactors := [2, 7, 68477] },
    .lucas { root := 2, primeFactors := [2, 17, 19, 53] },
    .lucas { root := 2, primeFactors := [2, 3, 17, 71, 80513981] },
    .lucas { root := 2, primeFactors := [2, 5, 4025699] },
    .lucas { root := 2, primeFactors := [2, 2012849] },
    .lucas { root := 3, primeFactors := [2, 125803] },
    .lucas { root := 3, primeFactors := [2, 3, 29, 241] },
    .lucas { root := 2, primeFactors := [2, 294793, 4229279, 399082391, 5239247429827] },
    .lucas { root := 10, primeFactors := [2, 3, 71, 173] },
    .lucas { root := 13, primeFactors := [2, 827, 2557] },
    .lucas { root := 2, primeFactors := [2, 3, 71] },
    .lucas { root := 7, primeFactors := [2, 5, 7, 5701177] },
    .lucas { root := 7, primeFactors := [2, 3, 13, 6091] },
    .lucas { root := 7, primeFactors := [2, 3, 5, 7, 29] },
    .lucas { root := 2, primeFactors := [2, 3, 757, 12149, 31649] },
    .lucas { root := 2, primeFactors := [2, 3037] },
    .lucas { root := 2, primeFactors := [2, 3, 11, 23] },
    .lucas { root := 3, primeFactors := [2, 23, 43] }])

end RecoveryJoinSplit.PallasGroup
