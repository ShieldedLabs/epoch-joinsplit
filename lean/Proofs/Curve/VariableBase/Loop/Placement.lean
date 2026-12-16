import Proofs.Curve.VariableBase.Products
import Proofs.Curve.VariableBase.Loop.Writer
import Proofs.Curve.VariableBase.Additions
import Proofs.Curve.FixedBase.FieldPlacement
import Proofs.Transaction.Root.Kernel

namespace Ironwood.R1CS.Circuit.JoinSplit.VariableBase.GLV
open PoseidonProof FourAdd FixedLookup PointFrame RecoveryBlake2 CompiledWitness RecoveryJoinSplit
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

abbrev Iter := Fin 2 × Fin 64
abbrev Task := Iter × Option (Fin 3)
def iterations := (List.finRange 2).product (List.finRange 64)
def tasks := iterations.product (none :: (List.finRange 3).map some)

theorem everyIter (j : Iter) : j∈iterations :=
  List.mem_product.mpr ⟨List.mem_finRange _,List.mem_finRange _⟩

theorem everyTask (v : Task) : v∈tasks := by
  refine List.mem_product.mpr ⟨everyIter v.1,?_⟩
  cases h : v.2 <;> simp

structure Plan {C} (a : Batch C) where
  field : PortProduct C false
  inv : Iter → Nat
  dest : ∀ (j : Iter) (r : Fin 3),
    FieldSite a.ops.doubleAdd.group (inv j) (prodPins r) false field a.ops.fx

def Plan.group {C a} (p : @Plan C a) (v : Task) : GroupMember C :=
  if v.2.isSome then p.field.member else a.ops.doubleAdd.group

def Plan.index {C a} (p : @Plan C a) (v : Task) : Nat :=
  match v.2 with | none => p.inv v.1 | some r => (p.dest v.1 r).inv

def Plan.loc {C a} (p : @Plan C a) (v : Task) : Invocation := ⟨(p.group v).group,p.index v⟩
def Plan.writes {C a} (p : @Plan C a) := tasks.map p.loc

def Plan.enter {C a} (p : @Plan C a) (j : Iter) (k : Fin 1275) :=
  (a.ops.doubleAdd.group.group.pinRef (p.inv j) (1+k.val),wire a.caller.group j.1.val (operand j.2 k.val))

def Plan.exit {C a} (p : @Plan C a) (j : Iter) (k : Fin 510) :=
  (a.caller.group.pinRef j.1.val (resultPin j.2+k.val),wire a.ops.doubleAdd.group.group (p.inv j) (64636+k.val))

structure Loops {C} (a : Batch C) extends Plan a where
  unique : Function.Injective fun v => (toPlan.loc v).address
  live : ∀ v, (toPlan.loc v).index < (toPlan.loc v).group.invocations
  boundPins : a.ops.doubleAdd.group.group.body.checkPinBounds
  callerSpace : 110227≤64*a.caller.group.body.usedWords
  childSpace : 65145≤64*a.ops.doubleAdd.group.group.body.usedWords
  program : Writer a.ops.doubleAdd
  inputs : ∀ j k, let x := toPlan.enter j k; bound C a.ops.ix x.1 x.2=true
  outputs : ∀ j k, let x := toPlan.exit j k; bound C a.ops.ix x.1 x.2=true

def loops? {C} (a : Batch C) (field : PortProduct C false) (layout : Tuned.Placement C) : Option (Loops a) := do
  let prog ← writer? a.ops.doubleAdd
  let invs ← collectFin? (n:=2) fun i => collectFin? fun j => (a.ops.atPin i.val (resultPin j)).map (·.childIndex)
  let inv (j : Iter) := invs j.1 j.2
  let dest ← collectFin? (n:=2) fun i => collectFin? (n:=64) fun j => collectFin? (n:=3) fun r => do
    let u := inv (i,j)
    let call ← (a.ops.fields "jsDoubleAdd" u).find? (·.site.retPin==(prodPins r).result)
    fieldSite? a.ops.doubleAdd.group u (prodPins r) false field a.ops.fx call.childIndex (layout.pins _ field.member.member)
  let p : Plan a := ⟨field,inv,fun j => dest j.1 j.2⟩
  let unique ← uniqueAddresses? tasks everyTask (fun v => (p.loc v).address)
  if ok : tasks.all (fun v => decide ((p.loc v).index < (p.loc v).group.invocations))=true ∧
      110227≤64*a.caller.group.body.usedWords ∧ 65145≤64*a.ops.doubleAdd.group.group.body.usedWords ∧
      (∀ j k, let x := p.enter j k; bound C a.ops.ix x.1 x.2=true) ∧
      (∀ j k, let x := p.exit j k; bound C a.ops.ix x.1 x.2=true) then
    return ⟨p,unique.down,fun v => of_decide_eq_true (List.all_eq_true.mp ok.1 v (everyTask _)),
      layout.pins _ a.ops.doubleAdd.group.member,ok.2.1,ok.2.2.1,prog.down,ok.2.2.2.1,ok.2.2.2.2⟩
  else none

structure Loops.Placed {C a} (p : @Loops C a) (W : Witness C.numWords) : Prop where
  parents : ∀ j : Iter, ∃ u v, Step a.ops.doubleAdd.group.group.body j.2 u v ∧
    (∀ k≤110227, a.caller.group.pinVal W j.1.val k=u k) ∧
    (∀ k≤64*a.ops.doubleAdd.group.group.body.usedWords, a.ops.doubleAdd.group.group.pinVal W (p.inv j) k=v k)
  fields : ∀ j r, (p.dest j r).Placed W

theorem Loops.install {C a} (p : @Loops C a) {s t} {valid : transferRules Orchard.parameters s t}
    {pub : Witness C.publicWords} {old : Witness C.numWords} (publicOld : C.toInstance.PublicHolds pub old)
    (words : checkWords C.numWords C.publicWords C.groups.toList)
    (prior : a.Placed valid old) (apart : Invocation.separate p.writes a.locations) :
    ∃ W, C.toInstance.PublicHolds pub W ∧ p.Placed W ∧ Invocation.Untouched p.writes old W := by
  obtain ⟨raw,ready,read⟩ := prior
  choose steps good using (fun j : Iter => Ready.step p.program (ready j.1).toReady j.2)
  have sub (j : Iter) (r : Fin 3) :=
    let h := (good j).products r
    p.field.make h.choose_spec.choose_spec.1 h.choose_spec.choose_spec.2.1 h.choose_spec.choose_spec.2.2
  let data : Task → Nat → Bool
    | (j,none) => steps j
    | (j,some r) => (sub j r).choose
  have unit : ∀ v, data v 0=true := by
    rintro ⟨j,_|r⟩
    · exact (good j).unit
    · exact (sub j r).choose_spec.1.unit
  obtain ⟨W,wp,pins,keep⟩ := installBatch old publicOld words tasks everyTask
    (fun v => (p.group v).group) p.index data (fun v => (p.group v).member) p.live p.unique unit
  have stable : Invocation.Untouched p.writes old W := fun v hv miss => keep _ hv.1 _ hv.2
    (fun j => miss _ (List.mem_map.mpr ⟨j,everyTask _,rfl⟩))
  refine ⟨W,wp,⟨fun j => ⟨_,_,good j,?_,pins (j,none)⟩,fun j r =>
    (p.dest j r).place (sub j r).choose_spec.1 (sub j r).choose_spec.2 (pins (j,none)) (pins (j,some r))⟩,stable⟩
  intro k hk
  let v : Job := (j.1,.caller)
  have preserved := stable (a.atJob v) ⟨a.caller.member,a.live v⟩
    (Invocation.outsideOfSeparate apart (List.mem_map.mpr ⟨v,every _,rfl⟩))
  exact (preserved k (hk.trans p.callerSpace)).trans (read v k (hk.trans p.callerSpace))

theorem Loops.Placed.move {C a} {p : @Loops C a} {W U} (h : p.Placed W)
    (stable : ∀ v, (p.loc v).Kept W U)
    (caller : ∀ i, (a.atJob (i,.caller)).Kept W U) : p.Placed U := by
  refine ⟨fun j => ?_,fun j r => (h.fields j r).transport (stable (j,none)) (stable (j,some r))⟩
  obtain ⟨u,v,step,left,right⟩ := h.parents j
  exact ⟨u,v,step,fun k hk => (caller j.1 k (hk.trans p.callerSpace)).trans (left k hk),
    fun k hk => (stable (j,none) k hk).trans (right k hk)⟩

structure Chain {C} (a : Batch C) where
  sums : Sums a
  loops : Loops a
  fields : Products.Plan a

def Chain.locations {C a} (b : @Chain C a) := (b.sums.locations ++ b.loops.writes) ++ b.fields.writes

def Chain.Placed {C a} (b : @Chain C a) {s t} (valid : transferRules Orchard.parameters s t) (W : Witness C.numWords) :=
  b.sums.Placed valid W ∧ b.loops.Placed W ∧ b.fields.Placed W

theorem Chain.install {C a} (b : @Chain C a) {s t} (valid : transferRules Orchard.parameters s t)
    {pub : Witness C.publicWords} (old : Witness C.numWords) (publicOld : C.toInstance.PublicHolds pub old)
    (words : checkWords C.numWords C.publicWords C.groups.toList)
    (apart : Invocation.separate b.sums.writes a.locations ∧ Invocation.separate b.loops.writes b.sums.locations ∧
      Invocation.separate b.fields.writes (b.sums.locations ++ b.loops.writes)) :
    ∃ W, C.toInstance.PublicHolds pub W ∧ b.Placed valid W ∧ Invocation.Untouched b.locations old W := by
  obtain ⟨mid,mp,adds,km⟩ := b.sums.install valid old publicOld words apart.1
  have separate : Invocation.separate b.loops.writes a.locations :=
    List.all_eq_true.mpr fun v hv => List.all_eq_true.mp apart.2.1 v (List.mem_append_left _ hv)
  obtain ⟨next,np,loop,ku⟩ := b.loops.install mp words adds.digits separate
  have sums := adds.move (fun v hv live => ku v live (Invocation.outsideOfSeparate apart.2.1 hv))
  have more : Invocation.separate b.fields.writes a.locations :=
    List.all_eq_true.mpr fun v hv => List.all_eq_true.mp apart.2.2 v
      (List.mem_append_left _ (List.mem_append_left _ hv))
  obtain ⟨W,wp,fields,kw⟩ := b.fields.install np words sums.digits more
  have stable := fun v hv live => kw v live (Invocation.outsideOfSeparate apart.2.2 hv)
  refine ⟨W,wp,⟨sums.move (fun v hv => stable v (List.mem_append_left _ hv)),loop.move ?_ ?_,fields⟩,?_⟩
  · intro v
    exact stable (b.loops.loc v) (List.mem_append_right _ (List.mem_map.mpr ⟨v,everyTask _,rfl⟩))
      ⟨(b.loops.group v).member,b.loops.live v⟩
  · intro i
    let v : Job := (i,.caller)
    exact stable (a.atJob v) (List.mem_append_left _ (List.mem_append_left _ (List.mem_map.mpr ⟨v,every _,rfl⟩)))
      ⟨a.caller.member,a.live v⟩
  · intro v hv miss
    have prior := fun x hx => miss x (List.mem_append_left _ hx)
    exact ((km v hv (fun x hx => prior x (List.mem_append_left _ hx))).trans
      (ku v hv (fun x hx => prior x (List.mem_append_right _ hx)))).trans
      (kw v hv (fun x hx => miss x (List.mem_append_right _ hx)))

theorem Chain.Placed.move {C a} {b : @Chain C a} {s t} {valid : transferRules Orchard.parameters s t} {W U}
    (h : b.Placed valid W) (stable : ∀ v∈b.locations, v.Active C → v.Kept W U) : b.Placed valid U := by
  have keep := fun v hv => stable v (List.mem_append_left _ hv)
  have caller (i) : (a.atJob (i,.caller)).Kept W U := by
    let v : Job := (i,.caller)
    exact keep (a.atJob v) (List.mem_append_left _ (List.mem_append_left _ (List.mem_map.mpr ⟨v,every _,rfl⟩)))
      ⟨a.caller.member,a.live v⟩
  refine ⟨h.1.move (fun v hv => keep v (List.mem_append_left _ hv)),h.2.1.move ?_ caller,h.2.2.move ?_ caller⟩
  · intro v
    exact keep (b.loops.loc v) (List.mem_append_right _ (List.mem_map.mpr ⟨v,everyTask _,rfl⟩))
      ⟨(b.loops.group v).member,b.loops.live v⟩
  · intro v
    exact stable (b.fields.loc v) (List.mem_append_right _ (List.mem_map.mpr ⟨v,Products.all _,rfl⟩))
      ⟨(b.fields.fields (Products.schedule v.2).sq).member.member,(b.fields.site v).live⟩

end Ironwood.R1CS.Circuit.JoinSplit.VariableBase.GLV
