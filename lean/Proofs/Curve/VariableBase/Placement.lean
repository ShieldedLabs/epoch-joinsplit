import Proofs.Curve.VariableBase.Split.Writer
import Proofs.Curve.VariableBase.Writer
import Proofs.Transaction.Root.Kernel
import Proofs.Compiler.Placement.Invocations
import Proofs.Compiler.Witness.Index

namespace Ironwood.R1CS.Circuit.JoinSplit.VariableBase.GLV
open TransferInputs RecoveryJoinSplit PoseidonProof CompiledWitness RecoveryBlake2
open RecoveryJoinSplit.PallasGroup (lift)
set_option maxRecDepth 8192
attribute [local irreducible] Orchard.parameters keys Point.scale

inductive Role
  | caller | split | digit (j : Fin 65)
  deriving DecidableEq

abbrev Job := Fin 2 × Role

def jobs := (List.finRange 2).product ([Role.caller,.split] ++ (List.finRange 65).map Role.digit)

theorem every (v : Job) : v∈jobs := by
  obtain ⟨j,r⟩ := v
  cases r <;> simp [jobs]

structure Places (C : ChipCircuit) where
  caller : GroupMember C
  ops : Four.Ops C
  splitIndex : Fin 2 → Nat
  digitIndex : Fin 2 → Fin 65 → Nat

def Places.member {C} (a : Places C) : Role → GroupMember C
  | .caller => a.caller
  | .split => a.ops.split
  | .digit _ => a.ops.digit.member

def Places.inv {C} (a : Places C) (i : Fin 2) : Role → Nat
  | .caller => i.val
  | .split => a.splitIndex i
  | .digit j => a.digitIndex i j

def Places.atJob {C} (a : Places C) (v : Job) : Invocation := ⟨(a.member v.2).group,a.inv v.1 v.2⟩
def Places.locations {C} (a : Places C) := jobs.map a.atJob

/-- The four controls, all eight full entries and all 765 return bits,
plus both sides of the signed scalar split. -/
inductive Link
  | controls (j : Fin 65) (k : Fin 6124)
  | result (j : Fin 65) (k : Fin 765)
  | scalar (k : Fin 255)
  | parts (k : Fin 264)

def links : List Link :=
  (List.finRange 255).map Link.scalar ++ (List.finRange 264).map Link.parts ++
  (List.finRange 65).flatMap fun j => (List.finRange 6124).map (Link.controls j) ++
    (List.finRange 765).map (Link.result j)

abbrev Pin := Role × Nat

def Link.ends : Link → Pin × Pin
  | .controls j k => ((.digit j,1+k.val),(.caller,source j k.val))
  | .result j k => ((.caller,digitStart j+k.val),(.digit j,outPin k.val))
  | .scalar k => ((.split,1+k.val),(.caller,511+k.val))
  | .parts k => ((.caller,27599+k.val),(.split,256+k.val))

def Places.ref {C} (a : Places C) (i : Fin 2) (x : Pin) :=
  (a.member x.1).group.pinRef (a.inv i x.1) x.2

def Places.lane {C} (a : Places C) (i : Fin 2) (link : Link) :=
  a.ops.ix (equation (a.ref i link.ends.1) [a.ref i link.ends.2])

def Places.fits {C} (a : Places C) (x : Pin) := x.2≤64*(a.member x.1).group.body.usedWords
instance {C} (a : Places C) (x : Pin) : Decidable (a.fits x) := Nat.decLe ..

def Places.check {C} (a : Places C) (i : Fin 2) (link : Link) :=
  let (d,s) := link.ends
  decide (a.fits d ∧ a.fits s) && bound C a.ops.ix (a.ref i d) [a.ref i s]

structure Batch (C : ChipCircuit) extends Places C where
  unique : Function.Injective fun v => (toPlaces.atJob v).address
  live : ∀ v, (toPlaces.atJob v).index < (toPlaces.atJob v).group.invocations
  run : Digit.schedule ops.digit.member.group.body
  bounded : ops.digit.member.group.body.checkPinBounds
  program : variableRun caller.group.body
  parentBounds : caller.group.body.checkPinBounds
  splitRun : FourSplit.Writer.Program ops.split.group.body
  splitBounds : ops.split.group.body.checkPinBounds
  wiring : ∀ i, ∀ link∈links, toPlaces.check i link=true

def load? {C} (caller : GroupMember C) (ops : Four.Ops C) : Option (Batch C) := do
  let writer ← FourSplit.Writer.program? ops.split.group.body
  let split ← collectFin? (n:=2) fun i => (ops.atPin i.val 27599).map (·.childIndex)
  let digits ← collectFin? (n:=2) fun i => collectFin? fun j => (ops.atPin i.val (digitStart j)).map (·.childIndex)
  let a : Places C := ⟨caller,ops,split,digits⟩
  let unique ← uniqueAddresses? jobs every (fun v => (a.atJob v).address)
  if h : jobs.all (fun v => decide ((a.atJob v).index < (a.atJob v).group.invocations)) = true ∧
      Digit.schedule ops.digit.member.group.body ∧ ops.digit.member.group.body.checkPinBounds ∧
      variableRun caller.group.body ∧ caller.group.body.checkPinBounds ∧ ops.split.group.body.checkPinBounds ∧
      (List.finRange 2).all (fun i => links.all (a.check i)) = true then
    return ⟨a,unique.down,fun v => of_decide_eq_true (List.all_eq_true.mp h.1 v (every _)),
      h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2.1,writer.down,h.2.2.2.2.2.1,
      fun i => List.all_eq_true.mp (List.all_eq_true.mp h.2.2.2.2.2.2 i (List.mem_finRange _))⟩
  else none

structure Finished {C} (a : Batch C) (w v : Nat → Bool) (p : RecoveryJoinSplit.PallasGroup.G)
    (parent split : Nat → Bool) (digit : Fin 65 → Nat → Bool) : Prop extends
    Complete a.caller.group.body a.ops.digit.member.group.body w v p parent split digit where
  splitSat : a.ops.split.group.body.LocalHolds split

theorem Batch.finish {C} (a : Batch C) {w v p parent split digit}
    (h : Complete a.caller.group.body a.ops.digit.member.group.body w v p parent split digit) (one : v 0=true) :
    ∃ z, Finished a w v p parent z digit := by
  obtain ⟨z,same,sat⟩ := a.splitRun split ((h.splitInput 0 (by decide)).symm.trans one) h.scalar
  have next : Ready a.ops.digit.member.group.body w v p parent z digit :=
    { h.toReady with
      splitInput := Reduction.agree_trans h.splitInput (Reduction.agree_lower same (by decide))
      scalar := FourSplit.Writer.transport same h.scalar
      parts := fun k hk => (h.parts k hk).trans (same _ (by omega)) }
  exact ⟨z,⟨next,h.sat,h.entries,h.imageSq,h.result⟩,sat⟩

def Batch.Placed {C} (a : Batch C) {s t} (valid : transferRules Orchard.parameters s t) (W : Witness C.numWords) :=
  ∃ raw : Fin 2 → Role → Nat → Bool,
    (∀ i, Finished a (seed t i) (splitSeed t i)
      (lift (t.inputs i).gd (valid.2.2 i).1.1) (raw i .caller) (raw i .split) (fun j => raw i (.digit j))) ∧
    ∀ v : Job, let x := a.atJob v
      ∀ k≤64*x.group.body.usedWords, x.group.pinVal W x.index k=raw v.1 v.2 k

theorem Batch.install {C} (a : Batch C) {s t} (valid : transferRules Orchard.parameters s t)
    {pub : Witness C.publicWords} (old : Witness C.numWords) (publicOld : C.toInstance.PublicHolds pub old)
    (words : checkWords C.numWords C.publicWords C.groups.toList) :
    ∃ W, C.toInstance.PublicHolds pub W ∧ a.Placed valid W ∧ Invocation.Untouched a.locations old W := by
  have build (i : Fin 2) := construct a.ops.digit.checked a.run (lift (t.inputs i).gd (valid.2.2 i).1.1)
    (seed t i) (splitSeed t i) (fun k _ => by simp [splitSeed,show 510+(1+k)=511+k by omega])
  choose before initial digits first using build
  choose w caller using (fun i => (first i).finish (seeded valid i) a.program)
  choose v ready using (fun i => a.finish (caller i) rfl)
  let raw (i : Fin 2) : Role → Nat → Bool
    | .caller => w i
    | .split => v i
    | .digit j => digits i j
  have unit (x : Job) : raw x.1 x.2 0=true := by
    obtain ⟨i,r⟩ := x
    cases r with
    | caller => exact ((ready i).early 0 (by decide)).symm
    | split => exact ((ready i).splitInput 0 (by decide)).symm
    | digit j => exact (ready i).first j
  obtain ⟨W,pubOK,read,keep⟩ := installBatch old publicOld words jobs every
    (fun j => (a.atJob j).group) (fun j => (a.atJob j).index) (fun j => raw j.1 j.2)
    (fun j => (a.member j.2).member) a.live a.unique unit
  exact ⟨W,pubOK,⟨raw,ready,read⟩,fun x hx miss => keep _ hx.1 _ hx.2
    (fun v => miss _ (List.mem_map.mpr ⟨v,every _,rfl⟩))⟩

theorem Batch.Placed.move {C} {a : Batch C} {s t} {valid : transferRules Orchard.parameters s t} {W U}
    (h : a.Placed valid W) (stable : ∀ v, (a.atJob v).Kept W U) : a.Placed valid U := by
  obtain ⟨raw,ready,read⟩ := h
  exact ⟨raw,ready,fun v k hk => (stable v k hk).trans (read v k hk)⟩

theorem Batch.Placed.splitGates {C} {a : Batch C} {s t} {valid : transferRules Orchard.parameters s t} {W}
    (h : a.Placed valid W) (i : Fin 2) : a.ops.split.group.body.LocalHolds (a.ops.split.group.pinVal W (a.splitIndex i)) := by
  obtain ⟨raw,ready,read⟩ := h
  intro e
  have same := localEq a.splitBounds (read (i,.split))
  exact (congrArg₂ Bool.and (same .a e) (same .b e)).trans (((ready i).splitSat e).trans (same .c e).symm)

theorem Batch.Placed.variableGates {C} {a : Batch C} {s t} {valid : transferRules Orchard.parameters s t} {W}
    (h : a.Placed valid W) (i : Fin 2) : a.caller.group.body.LocalHolds (a.caller.group.pinVal W i.val) := by
  obtain ⟨raw,ready,read⟩ := h
  intro e
  have same := localEq a.parentBounds (read (i,.caller))
  exact (congrArg₂ Bool.and (same .a e) (same .b e)).trans (((ready i).sat e).trans (same .c e).symm)

theorem Batch.Placed.gates {C} {a : Batch C} {s t} {valid : transferRules Orchard.parameters s t} {W}
    (h : a.Placed valid W) (i : Fin 2) (j : Fin 65) :
    let g := a.ops.digit.member.group
    g.body.LocalHolds (g.pinVal W (a.digitIndex i j)) := by
  obtain ⟨raw,ready,read⟩ := h
  intro _ e
  have same := localEq a.bounded (read (i,.digit j))
  exact ((congrArg₂ Bool.and (same .a e) (same .b e))).trans
    (((ready i).gates j e).trans (same .c e).symm)

theorem Batch.Placed.copy {C} {a : Batch C} {s t} {valid : transferRules Orchard.parameters s t} {W}
    (h : a.Placed valid W) (i : Fin 2) (link : Link) (hl : link∈links) : Path.ZeroLane W (a.lane i link) := by
  obtain ⟨raw,ready,read⟩ := h
  have ok := a.wiring i link hl
  simp only [Places.check,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨dst,src⟩,copied⟩ := ok
  have eq : raw i link.ends.1.1 link.ends.1.2=raw i link.ends.2.1 link.ends.2.2 := by
    cases link with
    | controls j k => exact (ready i).arguments j k.val k.isLt
    | result j k => exact (ready i).returned j k.val k.isLt
    | scalar k =>
      have same : splitSeed t i (1+k.val)=seed t i (511+k.val) := by
        simp [splitSeed,show 510+(1+k.val)=511+k.val by omega]
      exact ((ready i).splitInput (1+k.val) (by omega)).symm.trans
        (same.trans ((ready i).early _ (by omega)))
    | parts k => exact (ready i).parts k.val k.isLt
  apply NoteParent.copied copied
  have result := (read (i,link.ends.1.1) link.ends.1.2 dst).trans
    (eq.trans (read (i,link.ends.2.1) link.ends.2.2 src).symm)
  simpa only [eval,Bool.xor_false] using! result

end Ironwood.R1CS.Circuit.JoinSplit.VariableBase.GLV
