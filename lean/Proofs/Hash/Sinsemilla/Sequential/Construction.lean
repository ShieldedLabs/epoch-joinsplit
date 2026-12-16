import Proofs.Hash.Sinsemilla.Sequential.Chain

namespace Ironwood.R1CS.Circuit.JoinSplit.PositionalPorts.CachedDouble
open ParameterCheck Reduction RecoveryJoinSplit.PallasGroup
open RecoveryJoinSplit (Point)
local instance : Fact RecoveryJoinSplit.baseModulus.Prime := ⟨RecoveryJoinSplit.Tangent.basePrime⟩
attribute [local irreducible] RecoveryJoinSplit.Orchard.parameters
set_option maxRecDepth 8192

def TableProof.Filled {C point} (t : TableProof C point) (d : Fin 1024) (v : Nat → Bool) :=
  v 0=true ∧ PositionalLookup.Inputs v d ∧ t.member.group.body.LocalHolds v

theorem TableProof.build {C point} (t : TableProof C point) (d : Fin 1024) :
    ∃ v, t.Filled d v ∧ PointAt v t.pin (point d) := by
  let w := install (fun _ => true) 1 d.val
  obtain ⟨v,keep,sat⟩ := t.fill w rfl
  have unit : v 0=true := (keep 0 (by decide)).symm
  have inp : PositionalLookup.Inputs v d := by
    intro j
    rw [←keep _ (by omega)]
    simp [w,install]
  exact ⟨v,⟨unit,inp,sat⟩,t.read sat unit inp⟩

def Copies (a : Nat → Bool) (pin : Nat) (b : Nat → Bool) (dest : Nat) :=
  ∀ k : Fin 510, a (pin+k.val)=b (dest+k.val)

private theorem linked {a i b j p} (h : PointAt a i p) (g : PointAt b j p) : Copies a i b j :=
  fun k => (h k).trans (g k).symm

/-- One joint assignment of local pin functions along a hash, with explicit
copies between successive invocations. Physical placement is separate. -/
inductive Built {C : ChipCircuit} (f : Family C) (m : Message) (w : Nat → Bool) :
    Nat → (Nat → Bool) → Nat → Prop
  | start {v} (h : (f.tables.starts m.domain).Filled (m.digit w 0) v) :
      Built f m w 1 v (f.tables.starts m.domain).pin
  | step {i a pin u d z den diff} (previous : Built f m w i a pin)
      (j : Fin 109) (hj : j.val = m.count-1-i) (lt : j.val+1 < 109)
      (lo : (f.tables.positions j).Filled (m.digit w i) u)
      (hi : (f.tables.positions ⟨j.val+1,lt⟩).Filled (m.digit w i) d)
      (x : Copies a pin z 1) (y : Copies u (f.tables.positions j).pin z 511)
      (dbl : Copies d (f.tables.positions ⟨j.val+1,lt⟩).pin z 1021)
      (unit : z 0=true) (holds : f.member.group.body.LocalHolds z)
      (mul : ChordFrame.ProductConnection f.multiplier.chip false z 3315 3060 3826 den)
      (sub : ChordFrame.ProductConnection f.multiplier.chip false z 3315 30014 30269 diff) :
      Built f m w (i+1) z 31035

private theorem triple (p t r : Point) :
    ∃ v : Nat → Bool, v 0=true ∧ PointAt v 1 p ∧ PointAt v 511 t ∧ PointAt v 1021 r := by
  let a := install (fun _ => true) 1 (pointWord p)
  let b := install a 511 (pointWord t)
  let c := install b 1021 (pointWord r)
  refine ⟨c,rfl,fun k => ?_,fun k => ?_,fun k => ?_⟩
  · simpa [c,b,a,install,show 1+k.val<1021 by omega,show 1+k.val<511 by omega] using pointWordBit p k
  · simpa [c,b,install,show 511+k.val<1021 by omega] using pointWordBit t k
  · simpa [c,install] using pointWordBit r k

private theorem buildThrough {C} (f : Family C) (m : Message) (w : Nat → Bool)
    (ok : Valid m w m.count) (n : Nat) (lt : n < m.count) :
    ∃ v pin, Built f m w (n+1) v pin ∧ PointAt v pin (forget (Domain.before m w (n+1))) := by
  induction n with
  | zero =>
    obtain ⟨v,h,atStart⟩ := (f.tables.starts m.domain).build (m.digit w 0)
    refine ⟨_,_,.start h,?_⟩
    rw [Domain.start]
    cases m <;> exact atStart
  | succ n ih =>
    obtain ⟨a,pin,previous,first⟩ := ih (by omega)
    let p := Domain.before m w (n+1)
    let t := Domain.term m w (n+1)
    let j := m.count-1-(n+1)
    have hj : j+1 < 109 := by dsimp [j]; cases m <;> simp [Message.count] <;> omega
    obtain ⟨u,low,second⟩ := (f.tables.positions ⟨j,by omega⟩).build (m.digit w (n+1))
    obtain ⟨d,high,third⟩ := (f.tables.positions ⟨j+1,hj⟩).build (m.digit w (n+1))
    have eq : forget t = entryPoint j (m.digit w (n+1)) := Domain.termPoint ..
    have twice : forget (t+t)=entryPoint (j+1) (m.digit w (n+1)) := by
      rw [forget_add,eq,entryPoint,entryPoint,Function.iterate_succ_apply'];rfl
    have nz : t ≠ 0 := fun e => Domain.termFinite m w (n+1) (congrArg forget e)
    obtain ⟨v,one,x,y,both⟩ := triple (forget p) (forget t) (forget (t+t))
    obtain ⟨z,den,diff,keep,sat,prod,prod',out⟩ :=
      frameComplete f.frame f.squareWriter f.multiplier.write one nz x y both (ok _ lt)
    refine ⟨_,_,.step previous ⟨j,by omega⟩ rfl hj low high ?_ ?_ ?_
      ((keep 0 (by decide)).symm.trans one) sat prod prod',?_⟩
    · exact linked first (fun k => (keep _ (by omega)).symm.trans (x k))
    · rw [eq] at y
      exact linked second (fun k => (keep _ (by omega)).symm.trans (y k))
    · rw [twice] at both
      exact linked third (fun k => (keep _ (by omega)).symm.trans (both k))
    · rw [Domain.step m w (n+1)]
      exact out

/-- No additional exception is needed to fill all local gates and internal
operand and result copies for a defined key or note hash. -/
theorem hashComplete {C} (f : Family C) (m : Message) (w : Nat → Bool) {out : Point}
    (defined : RecoveryJoinSplit.Sequential.hash RecoveryJoinSplit.Orchard.parameters m.initial (m.bits w)
      = some out) : ∃ v pin, Built f m w m.count v pin ∧ PointAt v pin out := by
  obtain ⟨ok,eq⟩ := (valid_iff m w out).mp defined
  have small : 0 < m.count := by cases m <;> simp [Message.count]
  have built := buildThrough f m w ok (m.count-1) (by omega)
  rwa [show m.count-1+1=m.count by omega,eq] at built

end Ironwood.R1CS.Circuit.JoinSplit.PositionalPorts.CachedDouble
