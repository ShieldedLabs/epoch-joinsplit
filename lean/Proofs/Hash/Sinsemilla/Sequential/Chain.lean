import Proofs.Arithmetic.Field.ProductConnection
import Proofs.Hash.Sinsemilla.Sequential.Tables
import Proofs.Hash.Sinsemilla.Sequential.Hash
import Proofs.Hash.Sinsemilla.Sequential.Witness

namespace Ironwood.R1CS.Circuit.JoinSplit.PositionalPorts.CachedDouble
open RecoveryBlake2 ParameterCheck
open PoseidonProof hiding F
open RecoveryJoinSplit.PallasGroup
open RecoveryJoinSplit (Point)
local instance : Fact RecoveryJoinSplit.baseModulus.Prime := ⟨RecoveryJoinSplit.Tangent.basePrime⟩
local instance : NeZero RecoveryJoinSplit.baseModulus := ⟨by decide⟩
attribute [local irreducible] RecoveryJoinSplit.Orchard.parameters
set_option maxRecDepth 8192

structure Family (C : ChipCircuit) where
  member : GroupMember C
  frame : Frame member.group.body
  squareWriter : SquareWriter member.group.body
  multiplier : PointFrame.ProductGroup C false
  tables : Tables C
  mul : Arithmetic.mul.Spec multiplier.member.group.body
  ix : PortIndex

def family? (l : CircuitLayout) (tables : Tables l.circuit) (ix : PortIndex) :
    Option (Family l.circuit) := do
  let C := l.circuit
  let m ← groupByName C "jsPositional"
  let step ← l.defs.find? (fun d => d.body.name == "jsPositional")
  let frame ← frame? {step with body := m.group.body}
  let group ← groupByName C "pallasMul"
  let defn ← l.defs.find? (fun d => d.body.name == "pallasMul")
  let d := {defn with body := group.group.body}
  let wide ← ResidueFold.locateWide d
  let splits ← ResidueSplit.locate d
  let fields ← (ResidueIdentity.fieldSchedules d wide splits 0 1021).toOption
  let (_,s) ← fields[0]?
  let mul ← if h : Arithmetic.mul.certified group.group.body (fun _ => s) then
      some (PLift.up (arithmeticFamily_sound h)) else none
  let sq ← squareWriter? frame
  let writer ← ResidueIdentity.productWriter d false s
  return ⟨m,frame,sq,⟨group,d,rfl,writer⟩,tables,mul.down,ix⟩

def Valid (m : Message) (w : Nat → Bool) (n : Nat) :=
  ∀ j, j<n → allowed (Domain.before m w j) (Domain.term m w j)

private theorem advance (m : Message) (w : Nat → Bool) (out : Point)
    (xs : List (List Bool)) (i : Nat) (len : i+xs.length=m.count)
    (digits : ∀ j : Fin xs.length, RecoveryJoinSplit.chunkDigit xs[j.val] = m.digit w (i+j.val))
    (prior : Valid m w i) :
    evaluate (Domain.before m w i) xs = some out ↔
      Valid m w m.count ∧ forget (Domain.before m w m.count)=out := by
  induction xs generalizing i with
  | nil =>
    have e : i=m.count := by simpa using len
    subst i
    simp only [evaluate,Option.some.injEq,prior,true_and]
  | cons x xs ih =>
    have first := digits ⟨0,by simp⟩
    simp only [List.getElem_cons_zero,Nat.add_zero] at first
    have eq : m.count-1-i=xs.length := by simp only [List.length_cons] at len;omega
    have term : (2^xs.length : Nat) • Domain.generator (RecoveryJoinSplit.chunkDigit x) = Domain.term m w i :=
      by rw [first,Domain.term,eq]
    simp only [List.length_cons] at len
    rw [evaluate,term]
    split
    · rename_i ok
      rw [step_eq ok,←Domain.step]
      apply ih (i+1) (by omega)
      · intro j
        have d := digits ⟨j.val+1,by simp⟩
        simpa only [List.getElem_cons_succ,show i+(j.val+1)=i+1+j.val by omega] using d
      · intro k hk
        by_cases lt : k < i
        · exact prior k lt
        · exact (show i=k by omega) ▸ ok
    · rename_i bad
      exact ⟨fun e => (by cases e), fun h => (bad (h.1 i (by omega))).elim⟩

theorem valid_iff (m : Message) (w : Nat → Bool) (out : Point) :
    RecoveryJoinSplit.Sequential.hash RecoveryJoinSplit.Orchard.parameters m.initial (m.bits w) =
      some out ↔ Valid m w m.count ∧ forget (Domain.before m w m.count)=out := by
  have h := hash_eq (Domain.domain m) (m.bits w)
  dsimp only at h
  have len : ((m.bits w).toChunks 10).length=m.count := by rw [messageChunks];simp
  have first : Domain.before m w 0=(2^m.count : Nat) • Domain.domain m := by
    rw [Domain.before,Domain.prefixSum,add_zero]
  have init : forget (Domain.domain m)=m.initial := forget_lift _ _
  rw [init,len,←first] at h
  rw [←h,messageChunks]
  apply advance m w out _ 0 (by simp)
  · intro j
    simp [Message.digit]
  · intro j hj; omega

theorem definedHash (m : Message) (w : Nat → Bool) (safe : Valid m w m.count) :
    RecoveryJoinSplit.Sequential.hash RecoveryJoinSplit.Orchard.parameters m.initial (m.bits w) =
      some (forget (Domain.before m w m.count)) :=
  (valid_iff m w _).mpr ⟨safe,rfl⟩

end Ironwood.R1CS.Circuit.JoinSplit.PositionalPorts.CachedDouble
