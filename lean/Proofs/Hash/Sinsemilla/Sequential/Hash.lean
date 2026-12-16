import Proofs.Hash.Sinsemilla.Sequential.Step

namespace Ironwood.R1CS.Circuit.JoinSplit.PositionalPorts.CachedDouble
open RecoveryJoinSplit RecoveryJoinSplit.PallasGroup Sequential
local instance : Fact baseModulus.Prime := ⟨Tangent.basePrime⟩
noncomputable section

set_option maxRecDepth 18000 in
set_option maxHeartbeats 12000000 in
private theorem firstDigits : ∀ d : Fin 1024,
    let p := Orchard.parameters
    let s := p.sinsemilla d
    distinctX p.qIvk s ∧ distinctX (p.qIvk.add p.qIvk) s ∧
    distinctX p.qNote s ∧ distinctX (p.qNote.add p.qNote) s := by decide

attribute [local irreducible] Orchard.parameters

theorem startAllowed (m : Message) (d : Fin 1024) (n : Nat) :
    allowed ((2^(n+1) : Nat) • Domain.domain m) ((2^n : Nat) • Domain.generator d) := by
  let a := Domain.domain m
  let s := Domain.generator d
  have pre : distinctX (forget a) (forget s) ∧ distinctX (forget (a+a)) (forget s) := by
    rw [forget_add]
    simp only [a,s,Domain.domain,Domain.generator,forget_lift]
    obtain ⟨i,j,k,l⟩ := firstDigits d
    cases m
    · exact ⟨i,j⟩
    · exact ⟨k,l⟩
  rw [allowed_iff,←allowed_iff _ _ 0]
  change allowed ((2:Nat) • a) ((1:Nat) • s)
  rw [two_smul,one_smul]
  have h := (distinct _ _).mp pre.1
  have k := (distinct _ _).mp pre.2
  refine ⟨(distinct _ _).mpr ⟨k.1,double_ne h.2.1,?_,?_⟩, k.2.2.2⟩
  · intro eq
    have diff : a-s ≠ 0 := sub_ne_zero.mpr h.2.2.1
    exact double_ne diff (by rw [show a-s+(a-s)=a+a-(s+s) by abel,eq,sub_self])
  · intro eq
    have diff : a+s ≠ 0 := mt add_eq_zero_iff_eq_neg.mp h.2.2.2
    exact double_ne diff (by rw [show a+s+(a+s)=a+a+(s+s) by abel,eq,neg_add_cancel])

/-- A trace may use arbitrary field coordinates at intermediate positions.
The step theorem forces each pair to the intended curve point. -/
def Trace (p : XY) : List (List Bool) → XY → Prop
  | [], out => out = p
  | x::xs, out =>
    let t := (2^xs.length : Nat) • Domain.generator (chunkDigit x)
    ∃ slope next, equations p (xy t) (xy (t+t)) slope next ∧ Trace next xs out

private theorem nz (n : Nat) (d : Fin 1024) :
    (2^n : Nat) • Domain.generator d ≠ 0 := by
  induction n with
  | zero => simpa using Domain.genFinite d
  | succ n ih => rw [pow_succ,mul_comm,mul_smul,two_smul]; exact double_ne ih

theorem traceExact (xs : List (List Bool)) (p : G) (out : XY) :
    Trace (xy p) xs out ↔ (evaluate p xs).map PointAddition.coordinates = some out := by
  induction xs generalizing p with
  | nil => simp only [Trace,evaluate,Option.map_some,Option.some.injEq,xy,eq_comm]
  | cons x xs ih =>
    let t := (2^xs.length : Nat) • Domain.generator (chunkDigit x)
    have ht : t ≠ 0 := nz _ _
    rw [Trace,evaluate]
    split
    · rename_i ok
      rw [step_eq ok,←ih]
      constructor
      · rintro ⟨s,next,eq,tail⟩
        have e := ((stepExact p t ht next).mp ⟨s,eq⟩).2
        exact e ▸ tail
      · intro tail
        obtain ⟨s,h⟩ := (stepExact p t ht _).mpr ⟨ok,rfl⟩
        exact ⟨s,_,h,tail⟩
    · rename_i no
      constructor
      · rintro ⟨s,next,eq,_⟩
        exact (no ((stepExact p t ht next).mp ⟨s,eq⟩).1).elim
      · intro bad; cases bad

/-- Fold digit zero into a single lookup, without imposing any additional
condition on the message. No sequential hash evaluation is used here. -/
def withStart (m : Message) (xs : List (List Bool)) (out : XY) : Prop :=
  match xs with
  | [] => out = xy (Domain.domain m)
  | x::tail =>
    let p := (2^(tail.length+1) : Nat) • Domain.domain m
    let t := (2^tail.length : Nat) • Domain.generator (chunkDigit x)
    Trace (xy (p+t)) tail out

theorem hashExact (m : Message) (bits : List Bool) (out : XY) :
    withStart m (bits.toChunks 10) out ↔
    (Sequential.hash Orchard.parameters m.initial bits).map PointAddition.coordinates = some out := by
  have q : forget (Domain.domain m) = m.initial := forget_lift _ _
  have spec := hash_eq (Domain.domain m) bits
  dsimp only at spec
  rw [q] at spec
  rw [←spec]
  cases bits.toChunks 10 with
  | nil => simp [withStart,evaluate,xy,eq_comm]
  | cons x xs =>
    have ok := startAllowed m (chunkDigit x) xs.length
    rw [withStart,List.length_cons,evaluate,ite_eq_left ok,step_eq ok]
    exact traceExact _ _ _

end
end Ironwood.R1CS.Circuit.JoinSplit.PositionalPorts.CachedDouble
