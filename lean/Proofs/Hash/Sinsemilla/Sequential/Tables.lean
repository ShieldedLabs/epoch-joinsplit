import Proofs.Hash.Sinsemilla.Sequential.Lookup
import Proofs.Hash.Sinsemilla.Sequential.Frame
import Proofs.Hash.Sinsemilla.Positional.Export

namespace Ironwood.R1CS.Circuit.JoinSplit.PositionalPorts.CachedDouble
open PoseidonProof ParameterCheck RecoveryBlake2
open RecoveryJoinSplit (Point)
open RecoveryJoinSplit.Orchard (parameters)
open RecoveryJoinSplit.PallasGroup
local instance : Fact RecoveryJoinSplit.baseModulus.Prime := ⟨RecoveryJoinSplit.Tangent.basePrime⟩
attribute [local irreducible] RecoveryJoinSplit.Orchard.parameters
set_option maxRecDepth 8192

def startPoint (dom : Fin 2) (d : Fin 1024) : Point :=
  let n := if dom.val=0 then 51 else 109
  let q := if dom.val=0 then parameters.qIvk else parameters.qNote
  (double^[n] q).add (entryPoint (n-1) d)

/-- The proof is indexed by the selected group in the compiled circuit. -/
structure TableProof (C : ChipCircuit) (point : Fin 1024 → Point) where
  member : GroupMember C
  pin : Nat
  read : ∀ {w digit}, member.group.body.LocalHolds w → w 0=true →
    PositionalLookup.Inputs w digit → PointAt w pin (point digit)
  fill : ∀ w : Nat → Bool, w 0 = true → ∃ v, Reduction.Agree 11 w v ∧ member.group.body.LocalHolds v

def position? (C : ChipCircuit) (defs : Array ChipDef) (params : Parameters)
    (checked : ParameterCheck.check params 8 true) (j : Fin 109) :
    Option (TableProof C (entryPoint j.val)) := do
  let name := Positional.tableName j.val
  let m ← groupByName C name
  let d ← defs.find? (fun d => d.body.name == name)
  match row : params.positions[j.val]? with
  | none => none
  | some table =>
    if ok : SplitLookup.check {d with body := m.group.body} table then
      return ⟨m,1155,by
        intro w digit sat unit inp k
        have e := powerEntry parameters j.val 109 j.isLt digit
        have lookup : params.positions[j.val]?.bind (·[digit.val]?) =
            some (pointWord (entryPoint j.val digit)) := by
          rw [(check_iff ..).mp checked]
          change ((powers parameters 109).map (·.map pointWord))[j.val]?.bind (·[digit.val]?) = _
          rw [Array.getElem?_map]
          cases h : (powers parameters 109)[j.val]? with
          | none => simp [h] at e
          | some ps =>
            rw [h,Option.bind_some] at e
            simp only [Option.map_some,Option.bind_some,Array.getElem?_map,e,entryPoint]
        rw [row,Option.bind_some] at lookup
        have bit := SplitLookup.sound ok sat unit inp k
        rw [lookup,Option.getD_some] at bit
        exact bit.trans (pointWordBit _ _),by
        intro w _
        obtain ⟨v,h,e⟩ := SplitLookup.complete ok w
        exact ⟨v,h,e _ (fun _ _ => rfl)⟩⟩
    else none

def initial? (C : ChipCircuit) (defs : Array ChipDef) (params : Parameters)
    (ok : ParameterCheck.check params 8 true) (dom : Fin 2) :
    Option (TableProof C (startPoint dom)) := do
  let m ← groupByName C Positional.startNames[dom.val]!
  let d ← defs.find? (fun d => d.body.name == Positional.startNames[dom.val]!)
  match h : params.starts[dom.val]? with
  | none => none
  | some table =>
    if cert : PositionalLookup.check {d with body := m.group.body} table then
      return ⟨m,2055,by
        intro w digit sat unit inp k
        have e := checkedStart ok dom digit
        dsimp only at e
        rw [h,Option.bind_some] at e
        have bit := PositionalLookup.sound cert sat unit inp k.val k.isLt
        rw [e,Option.getD_some] at bit
        exact bit.trans (pointWordBit _ _),by
        intro w unit
        refine ⟨_,?_,PositionalLookup.complete cert unit (PositionalLookup.readInputs w)⟩
        intro i hi
        simp [PositionalLookup.witness,show i ≤ 10 by omega]⟩
    else none

structure Tables (C : ChipCircuit) where
  positions : ∀ j : Fin 109, TableProof C (entryPoint j.val)
  starts : ∀ j : Fin 2, TableProof C (startPoint j)

private def gather {n} {P : Fin n → Type} (f : ∀ j, Option (P j)) : Option (∀ j, P j) :=
  let cache := List.ofFn (fun i => (f i).map (fun t => (⟨i,t⟩ : Sigma P)))
  let read (j : Fin n) : Option (P j) := do
    let some (some ⟨k,v⟩) := cache[j.val]? | none
    if h : k=j then return h ▸ v else none
  if all : (List.finRange n).all (fun i => (read i).isSome) then
    some fun i => (read i).get (List.all_eq_true.mp all i (List.mem_finRange i))
  else none

def tables? (C : ChipCircuit) (defs : Array ChipDef) (params : Parameters)
    (ok : ParameterCheck.check params 8 true) : Option (Tables C) := do
  return ⟨← gather (position? C defs params ok), ← gather (initial? C defs params ok)⟩

structure Site where
  group : ChipGroup
  i : Nat
  pin : Nat

def Site.At {n} (s : Site) (W : Witness n) := PointAt (s.group.pinVal W s.i) s.pin

def Site.link (a b : Site) (C : ChipCircuit) (ix : PortIndex) :=
  (List.range 510).all fun k => bound C ix (b.group.pinRef b.i (b.pin+k)) (wire a.group a.i (a.pin+k))

theorem Site.move {C : ChipCircuit} {pub W} (sat : C.Satisfies pub W)
    {ix a b p} (h : Site.link a b C ix) (src : a.At W p) : b.At W p := by
  intro k
  have e := bound_sound sat (List.all_eq_true.mp h k.val (List.mem_range.mpr k.isLt))
  exact (by simpa only [wire,eval,ChipGroup.pinVal,Bool.xor_false] using e :
    b.group.pinVal W b.i (b.pin+k.val) = a.group.pinVal W a.i (a.pin+k.val)).trans (src k)

def TableProof.read? {C : ChipCircuit} {point} (f : TableProof C point) (ix : PortIndex)
    (parent : ChipGroup) (inv : Nat) (m : Message) (digit i : Nat) :
    Option {loc : Site // Global C fun W => loc.At W (point (m.digit (parent.pinVal W inv) digit))} := do
  let src (k : Nat) := if 10*digit+k<m.width then wire parent inv (m.pin (10*digit+k)) else []
  let g := f.member.group
  if h : i < g.invocations ∧ (List.range 10).all (fun k => bound C ix (g.pinRef i (1+k)) (src k)) then
    return ⟨⟨g,i,f.pin⟩,by
      intro pub W sat place
      have same : PositionalLookup.readDigit (g.pinVal W i)=m.digit (parent.pinVal W inv) digit := by
        apply lookupDigit
        intro k
        rw [chunkBit _ _ _ _ k.isLt]
        have v := bound_sound sat (List.all_eq_true.mp h.2 _ (List.mem_range.mpr k.isLt))
        simpa [src,Message.bit,apply_ite (eval W),wire,eval,ChipGroup.pinVal] using v
      rw [←same]
      exact f.read (C.frameHolds_of_checkedPlacement place sat f.member.member h.1)
        sat.1.2.2.1 (PositionalLookup.readInputs _)⟩
  else none

end Ironwood.R1CS.Circuit.JoinSplit.PositionalPorts.CachedDouble
