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

/-- Each digit after the start uses two lookups, one addition and two products. -/
inductive Part where
  | low | high | add | denominator | difference
  deriving DecidableEq

abbrev Offset (m : Message) := Fin (m.count-1)
abbrev Job (m : Message) := Option (Offset m × Part)
abbrev HashValues (m : Message) := Job m → Nat → Bool

def position {m : Message} (i : Offset m) : Fin 108 :=
  ⟨m.count-2-i.val,by cases m <;> simp [Message.count] <;> omega⟩

structure Segment {C} (f : Family C) (m : Message) (w : Nat → Bool)
    (i : Offset m) (v : Part → Nat → Bool) : Prop where
  low : (f.tables.positions (position i).castSucc).Filled (m.digit w (i.val+1)) (v .low)
  high : (f.tables.positions (position i).succ).Filled (m.digit w (i.val+1)) (v .high)
  first : PointAt (v .add) 1 (forget (Domain.before m w (i.val+1)))
  second : Copies (v .low) (f.tables.positions (position i).castSucc).pin (v .add) 511
  double : Copies (v .high) (f.tables.positions (position i).succ).pin (v .add) 1021
  unit : v .add 0=true
  holds : f.member.group.body.LocalHolds (v .add)
  mul : ChordFrame.ProductConnection f.multiplier.chip false (v .add) 3315 3060 3826 (v .denominator)
  sub : ChordFrame.ProductConnection f.multiplier.chip false (v .add) 3315 30014 30269 (v .difference)
  result : PointAt (v .add) 31035 (forget (Domain.before m w (i.val+2)))

structure Built {C} (f : Family C) (m : Message) (w : Nat → Bool) (v : HashValues m) : Prop where
  start : (f.tables.starts m.domain).Filled (m.digit w 0) (v none)
  step : ∀ i, Segment f m w i (fun part => v (some (i,part)))

/-- Hash invocations read only the declared message, even when the
enclosing transaction has since acquired additional witness values. -/
theorem Built.congr {C f m w v w'} (h : Built (C:=C) f m w v)
    (same : m.bits w = m.bits w') : Built f m w' v := by
  have digits : m.digit w = m.digit w' := by simp [Message.digit,same,funext_iff]
  have sums (n) : Domain.prefixSum m w n = Domain.prefixSum m w' n := by
    induction n with
    | zero => rfl
    | succ n ih => simp only [Domain.prefixSum,ih,Domain.term,digits]
  refine ⟨digits ▸ h.start,fun i => ?_⟩
  obtain ⟨lo,hi,a,b,d,one,sat,mul,sub,out⟩ := h.step i
  simp only [digits,Domain.before,sums] at lo hi a out
  exact ⟨lo,hi,a,b,d,one,sat,mul,sub,out⟩

/-- The preceding invocation is either the start table or the previous addition. -/
def source (m : Message) (i : Fin m.count) : Job m :=
  if h : i.val = 0 then none else some (⟨i.val-1,by omega⟩,.add)

def sourcePin {C} (f : Family C) (m : Message) (i : Fin m.count) : Nat :=
  if i.val = 0 then (f.tables.starts m.domain).pin else 31035

theorem Built.point {C f m w v} (h : Built (C:=C) f m w v) (i : Fin m.count) :
    PointAt (v (source m i)) (sourcePin f m i) (forget (Domain.before m w (i.val+1))) := by
  obtain ⟨_|n,lt⟩ := i
  · rw [Domain.start]
    obtain ⟨one,inp,sat⟩ := h.start
    have atStart := (f.tables.starts m.domain).read sat one inp
    cases m <;> exact atStart
  exact (h.step ⟨n,by omega⟩).result

theorem Built.link {C f m w v} (h : Built (C:=C) f m w v) (i : Offset m) :
    let j : Fin m.count := ⟨i.val,by omega⟩
    Copies (v (source m j)) (sourcePin f m j) (v (some (i,.add))) 1 :=
  linked (h.point _) (h.step i).first

def last (m : Message) : Fin m.count := ⟨m.count-1,by cases m <;> simp [Message.count]⟩

private theorem triple (p t r : Point) :
    ∃ v : Nat → Bool, v 0=true ∧ PointAt v 1 p ∧ PointAt v 511 t ∧ PointAt v 1021 r := by
  let a := install (fun _ => true) 1 (pointWord p)
  let b := install a 511 (pointWord t)
  let c := install b 1021 (pointWord r)
  refine ⟨c,rfl,fun k => ?_,fun k => ?_,fun k => ?_⟩
  · simpa [c,b,a,install,show 1+k.val<1021 by omega,show 1+k.val<511 by omega] using pointWordBit p k
  · simpa [c,b,install,show 511+k.val<1021 by omega] using pointWordBit t k
  · simpa [c,install] using pointWordBit r k

private theorem buildStep {C} (f : Family C) (m : Message) (w : Nat → Bool)
    (ok : Valid m w m.count) (i : Offset m) : ∃ v, Segment f m w i v := by
  let n := i.val
  have lt : n+1 < m.count := by omega
  let p := Domain.before m w (n+1)
  let t := Domain.term m w (n+1)
  let j := (position i).val
  have hj : j+1 < 109 := by have := (position i).isLt; omega
  obtain ⟨u,low,second⟩ := (f.tables.positions ⟨j,by omega⟩).build (m.digit w (n+1))
  obtain ⟨d,high,third⟩ := (f.tables.positions ⟨j+1,hj⟩).build (m.digit w (n+1))
  have eq : forget t = entryPoint j (m.digit w (n+1)) := by
    rw [Domain.termPoint,show m.count-1-(n+1)=j by simp [j,position,n];omega]
  have twice : forget (t+t)=entryPoint (j+1) (m.digit w (n+1)) := by
    rw [forget_add,eq,entryPoint,entryPoint,Function.iterate_succ_apply'];rfl
  have nz : t ≠ 0 := fun e => Domain.termFinite m w (n+1) (congrArg forget e)
  obtain ⟨v,one,x,y,both⟩ := triple (forget p) (forget t) (forget (t+t))
  obtain ⟨z,den,diff,keep,sat,prod,prod',out⟩ :=
    frameComplete f.frame f.squareWriter f.multiplier.write one nz x y both (ok _ lt)
  let values : Part → Nat → Bool
    | .low => u
    | .high => d
    | .add => z
    | .denominator => den
    | .difference => diff
  refine ⟨values,low,high,?_,?_,?_,(keep 0 (by decide)).symm.trans one,sat,prod,prod',?_⟩
  · exact fun k => (keep _ (by omega)).symm.trans (x k)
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
      = some out) : ∃ v : HashValues m, Built f m w v ∧
        PointAt (v (source m (last m))) (sourcePin f m (last m)) out := by
  obtain ⟨ok,eq⟩ := (valid_iff m w out).mp defined
  obtain ⟨start,h,_⟩ := (f.tables.starts m.domain).build (m.digit w 0)
  choose rest filled using buildStep f m w ok
  let v : HashValues m
    | none => start
    | some (i,part) => rest i part
  have built : Built f m w v := ⟨h,filled⟩
  refine ⟨v,built,?_⟩
  have result := built.point (last m)
  have small : 0 < m.count := by cases m <;> simp [Message.count]
  rwa [show (last m).val+1=m.count by simp [last];omega,eq] at result

end Ironwood.R1CS.Circuit.JoinSplit.PositionalPorts.CachedDouble
