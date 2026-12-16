import Proofs.Hash.Poseidon.Schedule
import Proofs.Hash.Blake2b.Ports

/-! Packed input, output and round-constant buses for the two nullifier
permutations. A sparse partial round additionally receives four matrix entries. -/
namespace Ironwood.R1CS.Circuit.JoinSplit.PoseidonProof
open RecoveryBlake2 PackedAdder
local instance : NeZero RecoveryJoinSplit.baseModulus := ⟨by decide⟩

structure RoundSite where
  group : ChipGroup
  instanceIndex : Nat
  definition : ChipDef
  caller : ChipGroup
  side : Nat
  resultPin : Nat
  state : Nat → Refs
  index : Fin 64
  sparse : Bool

def RoundSite.extra (a : RoundSite) : Nat := if a.sparse then 4 else 0

def RoundSite.coeff (a : RoundSite) (s : Schedule) (j : Nat) : F :=
  let round := s.round a.index
  if j < 3 then round.add (Fin.ofNat 3 j) else match j-3 with
    | 0 => round.mix 0 1 | 1 => round.mix 0 2 | 2 => round.mix 1 0 | _ => round.mix 2 0

def RoundSite.arg (a : RoundSite) (s : Schedule) (k : Nat) : Refs :=
  if k < 765 then a.state k else
    let bit := k-765
    constant ((a.coeff s (bit/255)).val.testBit (bit%255))

def RoundSite.out (a : RoundSite) (k : Nat) : Refs :=
  (a.definition.output[k]?.getD #[]).toList.map (a.group.pinRef a.instanceIndex)

def RoundSite.check (a : RoundSite) (s : Schedule) (C : ChipCircuit) (ix : PortIndex) : Bool :=
  (List.range (255*(6+a.extra))).all (fun k =>
    bound C ix (a.group.pinRef a.instanceIndex (1+k)) (a.arg s k)) &&
    (List.range 765).all (fun k =>
      bound C ix (a.caller.pinRef a.side (a.resultPin+k)) (a.out k))

def RoundSite.requests (a : RoundSite) (s : Schedule) : Array Refs := Id.run do
  let mut rs := #[]
  for k in [:255*(6+a.extra)] do
    rs := rs.push (equation (a.group.pinRef a.instanceIndex (1+k)) (a.arg s k))
  for k in [:765] do rs := rs.push (equation (a.caller.pinRef a.side (a.resultPin+k)) (a.out k))
  return rs

/-- The actual packed frame reads precisely each certified constant and
sparse MDS entry, as a canonical little-endian field representative. -/
theorem roundWord {C : ChipCircuit} {pub : Witness C.publicWords} {W : Witness C.numWords}
    (sat : C.Satisfies pub W) {a : RoundSite} {s : Schedule} {ix} (ok : a.check s C ix)
    (j : Nat) (hj : j < 3+a.extra) :
    (decode (a.group.pinVal W a.instanceIndex) (consecutive (766+255*j)) 255).toNat =
      (a.coeff s j).val := by
  apply Nat.eq_of_testBit_eq
  intro k
  rw [BitVec.testBit_toNat]
  by_cases small : k < 255
  · have haveArg := List.all_eq_true.mp (Bool.and_eq_true_iff.mp ok).1 (765+255*j+k)
      (List.mem_range.mpr (by omega))
    have lane := bound_sound sat haveArg
    rw [decode_bit _ _ small]
    change parity _ [766+255*j+k] = _
    simp only [RoundSite.arg,show ¬765+255*j+k < 765 by omega,↓reduceIte,
      show (765+255*j+k-765)/255 = j by omega,show (765+255*j+k-765)%255 = k by omega,evalConst sat] at lane
    simpa only [parity,Bool.xor_false,ChipGroup.pinVal,show 766+255*j+k = 1+(765+255*j+k) by omega] using lane
  · have n : (a.coeff s j).val < 2^255 := (ZMod.val_lt _).trans (by decide)
    rw [BitVec.getLsbD_of_ge _ k (by omega),Nat.testBit_lt_two_pow (n.trans_le (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_lt small)))]

theorem roundStateBit {C : ChipCircuit} {pub : Witness C.publicWords} {W : Witness C.numWords}
    (sat : C.Satisfies pub W) {a : RoundSite} {s : Schedule} {ix} (ok : a.check s C ix) (k : Fin 765) :
    a.group.pinVal W a.instanceIndex (1+k.val) = eval W (a.state k.val) := by
  have h := bound_sound sat (List.all_eq_true.mp (Bool.and_eq_true_iff.mp ok).1 k.val
    (List.mem_range.mpr (by omega)))
  simpa only [RoundSite.arg,k.isLt,↓reduceIte,ChipGroup.pinVal] using h

theorem roundReturnBit {C : ChipCircuit} {pub : Witness C.publicWords} {W : Witness C.numWords}
    (sat : C.Satisfies pub W) {a : RoundSite} {s : Schedule} {ix} (ok : a.check s C ix) (k : Fin 765) :
    a.caller.pinVal W a.side (a.resultPin+k.val) = eval W (a.out k.val) :=
  bound_sound sat (List.all_eq_true.mp (Bool.and_eq_true_iff.mp ok).2 k.val (List.mem_range.mpr k.isLt))

private def singletonPins (call : CallSite) : Option (Array Nat) :=
  (Array.range 765).mapM fun k => do
    let .bound #[p] ← call.args[k]? | none
    return p

/-- The ordinary sparse schedule forwards each round return directly.
Only the two tuned conversions source their three coordinates from the local
field operations in the permutation parent. -/
def sites (C : ChipCircuit) (defs : Array ChipDef) (tuned : Bool) : Option (Array RoundSite) := do
  let get := fun name => C.groups.find? (fun g => g.body.name == name)
  let caller ← get "jsPoseidon"
  let perm ← defs.find? (fun d => d.body.name == "jsPoseidon")
  let rounds := perm.calls.filter (fun c => c.callee.startsWith "jsPoseidon")
  guard (caller.invocations == 2 && rounds.size == 64)
  let mut result := #[]
  for side in [:2] do
    let mut count : Std.HashMap String Nat := {}
    for i in List.finRange 64 do
      let call := rounds[i.val]!
      let g ← get call.callee
      let d ← defs.find? (fun d => d.body.name == call.callee)
      let n := count[call.callee]?.getD 0
      let used := side*(g.invocations/2)+n
      guard (used < g.invocations && g.invocations == 2*(rounds.filter (fun c => c.callee == call.callee)).size &&
        call.retPin > 0 && call.retBits == 765 && d.output.size == 765)
      count := count.insert call.callee (n+1)
      let state : Nat → Refs ← if i.val == 0 then
          pure (fun k => if k < 510 then wire caller side (1+k) else constant (k == 575))
        else if tuned && (i.val == 4 || i.val == 60) then do
          let pins ← singletonPins call
          pure fun k => wire caller side pins[k]!
        else pure fun k => wire caller side (rounds[i.val-1]!.retPin+k)
      result := result.push ⟨g,used,d,caller,side,call.retPin,state,i,!tuned && call.callee == "jsPoseidonPartial"⟩
  return result

end Ironwood.R1CS.Circuit.JoinSplit.PoseidonProof
