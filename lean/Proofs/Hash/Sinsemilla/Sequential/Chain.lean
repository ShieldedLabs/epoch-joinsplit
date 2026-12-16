import Proofs.Arithmetic.Field.ProductConnection
import Proofs.Hash.Sinsemilla.Sequential.Tables
import Proofs.Hash.Sinsemilla.Sequential.Hash
import Proofs.Hash.Sinsemilla.Sequential.Witness

namespace Ironwood.R1CS.Circuit.JoinSplit.PositionalPorts.CachedDouble
open RecoveryBlake2 ParameterCheck
open PoseidonProof hiding F
open RecoveryJoinSplit.PallasGroup
open RecoveryJoinSplit (Point)
open PointFrame (FieldCall FieldWitness Reads)
local instance : Fact RecoveryJoinSplit.baseModulus.Prime := ⟨RecoveryJoinSplit.Tangent.basePrime⟩
local instance : NeZero RecoveryJoinSplit.baseModulus := ⟨by decide⟩
attribute [local irreducible] RecoveryJoinSplit.Orchard.parameters
set_option maxRecDepth 8192

private def product (second result : Nat) : FieldCall :=
  ⟨.mul,fun i => .pin (if i=0 then 3315 else second),result⟩

private theorem productRead {C : ChipCircuit} {pub W} (sat : C.Satisfies pub W)
    (layout : checkFramePlacement C.numPackets 0 C.groups.toList)
    {ix g i arg out} (call : FieldWitness C ix g i (product arg out))
    (s d : F) (hs : Reads (g.pinVal W i) 3315 s) (hd : Reads (g.pinVal W i) arg d) :
    Reads (g.pinVal W i) out (s*d) := by
  let w := g.pinVal W i
  change natAt w 3315 = s.val at hs
  change natAt w arg = d.val at hd
  change natAt w out = (s*d).val
  have h := FieldWitness.value sat layout call (show 0 < 1 by decide)
  change natAt w out = ((natAt w 3315 : F)*(natAt w arg : F)).val at h
  simpa only [hs,hd,ZMod.natCast_zmod_val] using h

structure Family (C : ChipCircuit) where
  member : GroupMember C
  frame : Frame member.group.body
  squareWriter : SquareWriter member.group.body
  multiplier : PointFrame.ProductGroup C false
  tables : Tables C
  mul : PointFrame.CertifiedArithmetic C .mul
  calls : Array ChildUse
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
  let mul ← PointFrame.certifyArithmetic C .mul "pallasMul" (fun _ => s)
  let calls ← arithmeticCalls l (· == "jsPositional")
  let sq ← squareWriter? frame
  let writer ← ResidueIdentity.productWriter d false s
  return ⟨m,frame,sq,⟨group,d,rfl,writer⟩,tables,mul,calls,ix⟩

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

structure State (C : ChipCircuit) (parent : ChipGroup) (inv : Nat) (m : Message) (n : Nat) where
  loc : Site
  result : Global C fun W =>
    let w := parent.pinVal W inv
    loc.At W (forget (Domain.before m w n)) ∧ Valid m w n

/-- Invocation numbers are untrusted hints. All direct child-to-child copies
are checked against their physical addresses in the batched kernel. -/
def run {C : ChipCircuit} (f : Family C) (parent : ChipGroup) (inv : Nat) (m : Message)
    (ids : Array Nat) : (i : Nat) → i < m.count → Option (State C parent inv m (i+1))
  | 0, _ => do
    let idx ← ids[0]?
    let start ← (f.tables.starts m.domain).read? f.ix parent inv m 0 idx
    return ⟨start.val,by
      intro pub W sat place
      let w := parent.pinVal W inv
      have e : startPoint m.domain (m.digit w 0) = m.startPoint w := by cases m <;> rfl
      refine ⟨?_,?_⟩
      · change start.val.At W (forget (Domain.before m w 1))
        rw [Domain.start,←e]
        exact start.property sat place
      · intro j bound
        have small : 0 < m.count := by cases m <;> simp [Message.count]
        change allowed (Domain.before m w j) (Domain.term m w j)
        rw [show j=0 by omega,Domain.before,Domain.prefixSum,add_zero,Domain.term,Nat.sub_zero]
        exact (show m.count-1+1=m.count by omega) ▸ startAllowed m (m.digit w 0) (m.count-1)⟩
  | i+1, hi => do
    let prev ← run f parent inv m ids i (by omega)
    let j := m.count-2-i
    have hj : j+1 < 109 := by dsimp [j];cases m <;> simp [Message.count] <;> omega
    let left ← ids[3*i+1]?
    let right ← ids[3*i+2]?
    let n ← ids[3*i+3]?
    let u ← (f.tables.positions ⟨j,by omega⟩).read? f.ix parent inv m (i+1) left
    let d ← (f.tables.positions ⟨j+1,hj⟩).read? f.ix parent inv m (i+1) right
    let g := f.member.group
    let den ← PointFrame.fieldWitness? f.ix g n f.calls (product 3060 3826) f.mul
    let diff ← PointFrame.fieldWitness? f.ix g n f.calls (product 30014 30269) f.mul
    if h : n<g.invocations ∧ prev.loc.link ⟨g,n,1⟩ C f.ix ∧
        u.val.link ⟨g,n,511⟩ C f.ix ∧ d.val.link ⟨g,n,1021⟩ C f.ix then
      return ⟨⟨g,n,31035⟩,by
        intro pub W sat place
        let w := parent.pinVal W inv
        let t := Domain.term m w (i+1)
        let p := Domain.before m w (i+1)
        obtain ⟨a,safe⟩ := prev.result sat place
        have b := u.property sat place
        have dbl := d.property sat place
        have eq : forget t = entryPoint j (m.digit w (i+1)) := by
          rw [Domain.termPoint,show m.count-1-(i+1)=j by dsimp [j];omega]
        have twice : forget (t+t)=entryPoint (j+1) (m.digit w (i+1)) := by
          rw [forget_add,eq,entryPoint,entryPoint,Function.iterate_succ_apply'];rfl
        have nz : t ≠ 0 := fun e => Domain.termFinite m w (i+1) (congrArg forget e)
        have pins : Products (g.pinVal W n) := ⟨productRead sat place den, productRead sat place diff⟩
        have out := frameSound (w:=g.pinVal W n) f.frame sat.1.2.2.1
          (C.frameHolds_of_checkedPlacement place sat f.member.member h.1) pins nz
          (p:=p) (Site.move sat h.2.1 a) (Site.move sat h.2.2.1 (by rw [eq]; exact b))
          (Site.move sat h.2.2.2 (by rw [twice]; exact dbl))
        refine ⟨?_,?_⟩
        · change PointAt (g.pinVal W n) 31035 (forget (Domain.before m w (i+1+1)))
          rw [Domain.step m w (i+1)]
          exact out.2
        · intro k hk
          by_cases lt : k < i+1
          · exact safe _ lt
          · exact (show i+1=k by omega) ▸ out.1⟩
    else none

end Ironwood.R1CS.Circuit.JoinSplit.PositionalPorts.CachedDouble
