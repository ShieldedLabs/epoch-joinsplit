import Proofs.Hash.Poseidon.BasisWitness

namespace Ironwood.R1CS.Circuit.JoinSplit.PoseidonProof.PermutationParent
open PackedAdder Reduction Matrix PointFrame
local instance : NeZero RecoveryJoinSplit.baseModulus := ⟨by decide⟩
attribute [local irreducible] RecoveryJoinSplit.Orchard.parameters RecoveryJoinSplit.poseidon

abbrev Offsets := Fin 64 → Nat

structure Change (d : ChipDef) (s : Schedule) (atPin : Offsets) (i : Fin 63) (e : Nat) where
  b : Basis
  child : Nat
  matrix : b.matrix=(s.round i.succ).enter
  checked : checkedOps d (changeOps b) (changePins (atPin i.castSucc) e child)
  clear : ∀ j : Fin 65, let seg := region atPin j
    seg.start+seg.width≤atPin i.castSucc+765 ∨ atPin i.castSucc+3576≤seg.start

def Change.window? (d : ChipDef) (s : Schedule) (atPin : Offsets) (i : Fin 63) (e : Nat) :
    Option (Change d s atPin i e) := do
  let m := (s.round i.succ).enter
  let b : Basis := ⟨m 0 0,m 1 1,m 1 2,m 2 1,m 2 2⟩
  let child ← d.calls.findIdx? (fun c => c.retPin==atPin i.castSucc+765)
  if ck : b.matrix=m ∧ checkedOps d (changeOps b) (changePins (atPin i.castSucc) e child) ∧
      ∀ j : Fin 65, let seg := region atPin j
        seg.start+seg.width≤atPin i.castSucc+765 ∨ atPin i.castSucc+3576≤seg.start then
    return ⟨b,child,ck.1,ck.2.1,ck.2.2⟩
  else none

def Change.Correct {d s atPin i e} (h : Change d s atPin i e) (x y : F) (w : Nat → Bool) :=
  Changed d.body h.b (atPin i.castSucc) e h.child (afterRound s x y i.castSucc) w

theorem Change.fill {d s atPin i e} (h : Change d s atPin i e) {x y : F} {old : Nat → Bool}
    (one : old 0=true) (fields : Words atPin s x y old)
    (prior : ∀ z, Agree (atPin i.castSucc+765) old z → PrefixHolds d.body z e) :
    ∃ w, w 0=true ∧ Words atPin s x y w ∧ Agree (atPin i.castSucc+765) old w ∧
      ∀ z, Agree (atPin i.castSucc+3576) w z → h.Correct x y z := by
  obtain ⟨w,other,result⟩ := changeWindow _ _ _ _ h.checked _ old one (fields.states i.castSucc) prior
  refine ⟨w,(other 0 (Or.inl (by omega))).trans one,fields.ofFields ?_,fun p hp => (other p (Or.inl hp)).symm,result⟩
  intro j k hk
  have sep := h.clear j
  dsimp only at sep
  exact other _ (by rcases sep with lo|hi <;> omega)

inductive Changes (d : ChipDef) (s : Schedule) (atPin : Offsets) where
  | identity
  | pair (early : Change d s atPin 3 0) (late : Change d s atPin 59 1536)
      (ordered : atPin 3+3576≤atPin 59+765)

def Changes.gates {d s atPin} : Changes d s atPin → Nat
  | .identity => 0
  | .pair .. => 3072

def Changes.Holds {d s atPin} (changes : Changes d s atPin) (x y : F) (w : Nat → Bool) : Prop :=
  match changes with
  | .identity => True
  | .pair early late _ => early.Correct x y w ∧ late.Correct x y w

theorem Changes.fill {d s atPin x y old} (changes : Changes d s atPin) (one : old 0=true)
    (words : Words atPin s x y old) :
    ∃ w, w 0=true ∧ Words atPin s x y w ∧ changes.Holds x y w ∧ PrefixHolds d.body w changes.gates := by
  cases changes with
  | identity => exact ⟨old,one,words,trivial,fun _ h => False.elim (Nat.not_lt_zero _ h)⟩
  | pair early late ordered =>
    obtain ⟨w,unitW,wordsW,_,first⟩ := early.fill one words (fun _ _ _ h => False.elim (Nat.not_lt_zero _ h))
    have bound : atPin (3 : Fin 63).castSucc+3576≤atPin (59 : Fin 63).castSucc+765 := ordered
    have prior := fun z (agree : Agree (atPin (59 : Fin 63).castSucc+765) w z) =>
      (first z (fun p hp => agree p (Nat.lt_of_lt_of_le hp bound))).gates
    obtain ⟨u,unitU,wordsU,keep,second⟩ := late.fill unitW wordsW prior
    have last := second u (fun _ _ => rfl)
    exact ⟨u,unitU,wordsU,⟨first u (fun p hp => keep p (Nat.lt_of_lt_of_le hp bound)),last⟩,last.gates⟩

def padding (b : ChipBody) (start : Nat) :=
  (List.range (64*b.packets-start)).all fun i => gateAt b (start+i) [] [] []

structure Layout (d : ChipDef) (s : Schedule) (atPin : Offsets) where
  space : BusWriter.valid (region atPin) (64*d.body.usedWords)
  changes : Changes d s atPin
  tailGates : padding d.body changes.gates
  returns : d.output=Array.ofFn (fun k : Fin 255 => #[atPin (Fin.last 63)+k.val])

def layout? (d : ChipDef) (s : Schedule) (atPin : Offsets) (tuned : Bool) : Option (Layout d s atPin) := do
  let changes ← if tuned then do
    let early ← Change.window? d s atPin 3 0
    let late ← Change.window? d s atPin 59 1536
    if le : atPin 3+3576≤atPin 59+765 then pure (Changes.pair early late le) else none
    else pure .identity
  if ck : BusWriter.valid (region atPin) (64*d.body.usedWords) ∧ padding d.body changes.gates ∧
      d.output=Array.ofFn (fun k : Fin 255 => #[atPin (Fin.last 63)+k.val]) then
    return ⟨ck.1,changes,ck.2.1,ck.2.2⟩
  else none

structure Frame {d s atPin} (l : Layout d s atPin) (x y : F) (w : Nat → Bool) : Prop where
  unit : w 0=true
  words : Words atPin s x y w
  changes : l.changes.Holds x y w
  gates : d.body.LocalHolds w

/-- Construct every local gate and all 64 round-return regions of a permutation
parent. The two tuned basis changes are computed in their own scratch ranges. -/
theorem Layout.complete {d s atPin} (l : Layout d s atPin) (x y : F) : ∃ w, Frame l x y w := by
  obtain ⟨one,fields⟩ := buffered l.space s x y (fun _ => true) rfl
  obtain ⟨w,unit,words,changes,prefixOk⟩ := l.changes.fill one fields
  refine ⟨w,⟨unit,words,changes,fun i => ?_⟩⟩
  change HoldsAt d.body w i.val
  by_cases active : i.val<l.changes.gates
  · exact prefixOk _ active
  · have ix : i.val-l.changes.gates<64*d.body.packets-l.changes.gates := by have := i.isLt;omega
    have h := List.all_eq_true.mp l.tailGates _ (List.mem_range.mpr ix)
    rw [show l.changes.gates+(i.val-l.changes.gates)=i.val by omega] at h
    exact (gateAt_iff h w).mpr rfl

theorem Frame.result {d s atPin x y w} {l : Layout d s atPin} (ready : Frame l x y w)
    (model : s.check RecoveryJoinSplit.Orchard.parameters) (k : Fin 255) :
    parity w d.output[k.val]!.toList=(RecoveryJoinSplit.poseidon RecoveryJoinSplit.Orchard.parameters x y).val.testBit k.val := by
  have bit := readBit (ready.words.states (Fin.last 63) 0) k.isLt
  have last : afterRound s x y (Fin.last 63) 0=RecoveryJoinSplit.poseidon RecoveryJoinSplit.Orchard.parameters x y :=
    prefixResult model x y
  have compat (t : F) : ZMod.val t=(show RecoveryJoinSplit.Base from t).val := rfl
  have eqn := (congrArg (fun a : F => ZMod.val a) last).trans (compat _)
  simpa [l.returns,parity] using bit.trans (congrArg (fun n : Nat => n.testBit k.val) eqn)

end Ironwood.R1CS.Circuit.JoinSplit.PoseidonProof.PermutationParent
