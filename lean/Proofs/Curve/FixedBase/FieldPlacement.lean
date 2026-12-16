import Proofs.Curve.FixedBase.ChildPlacement
import Proofs.Arithmetic.Field.ProductConnection

namespace Ironwood.R1CS.Circuit.JoinSplit.FixedLookup
open PackedAdder PoseidonProof RecoveryBlake2 CompiledWitness PointFrame

abbrev Fields (C : ChipCircuit) := (sq : Bool) → PortProduct C sq

def called {width} (inlineSquare : Bool) (j : WindowJob width) (r : Fin 3) :=
  !(inlineSquare && !cached j && isSquare r)

abbrev FieldJob (width : Nat) (inlineSquare : Bool) :=
  {v : WindowJob width × Fin 3 // called inlineSquare v.1 v.2=true}

private def candidates (width : Nat) : List (WindowJob width × Fin 3) :=
  (allJobs width).flatMap fun j => (List.finRange 3).map fun r => (j,r)

def FieldJob.all (width : Nat) (inlineSquare : Bool) : List (FieldJob width inlineSquare) :=
  ((candidates width).filter (fun v => called inlineSquare v.1 v.2)).attach.map
    fun v => ⟨v.val,((List.mem_filter (p:=fun j : WindowJob width × Fin 3 => called inlineSquare j.1 j.2)).mp v.property).2⟩

theorem FieldJob.covers {width sq} (v : FieldJob width sq) : v∈FieldJob.all width sq := by
  have raw : v.val∈candidates width := List.mem_flatMap.mpr
    ⟨v.val.1,everyJob _,List.mem_map.mpr ⟨v.val.2,List.mem_finRange _,rfl⟩⟩
  have h := (List.mem_filter (p:=fun j : WindowJob width × Fin 3 => called sq j.1 j.2)).mpr ⟨raw,v.property⟩
  exact List.mem_map.mpr ⟨⟨v.val,h⟩,List.mem_attach _ _,Subtype.ext rfl⟩

/-- Physical input and output pins of one 255-bit arithmetic call. -/
structure FieldSite {C} (parent : GroupMember C) (outer : Nat) (r : FactorPins) (sq : Bool) (f : PortProduct C sq)
    (ix : PortIndex) where
  inv : Nat
  active : inv<f.member.group.invocations
  bounds : f.member.group.body.checkPinBounds
  leftSpace : r.first+254≤64*parent.group.body.usedWords
  rightSpace : r.second+254≤64*parent.group.body.usedWords
  retSpace : r.result+254≤64*parent.group.body.usedWords
  space : max (if sq then 255 else 510) (f.resultPin+254)≤64*f.member.group.body.usedWords
  left : ∀ k : Fin 255, bound C ix (f.member.group.pinRef inv (1+k.val)) (wire parent.group outer (r.first+k.val))
  right : sq=false → ∀ k : Fin 255, bound C ix (f.member.group.pinRef inv (256+k.val)) (wire parent.group outer (r.second+k.val))
  result : ∀ k : Fin 255, bound C ix (parent.group.pinRef outer (r.result+k.val)) (wire f.member.group inv (f.resultPin+k.val))

def fieldSite? {C} (parent : GroupMember C) (outer : Nat) (r : FactorPins) (sq : Bool) (f : PortProduct C sq)
    (ix : PortIndex) (inv : Nat) (bounds : f.member.group.body.checkPinBounds) : Option (FieldSite parent outer r sq f ix) := do
  if h : inv<f.member.group.invocations ∧
      r.first+254≤64*parent.group.body.usedWords ∧ r.second+254≤64*parent.group.body.usedWords ∧
      r.result+254≤64*parent.group.body.usedWords ∧ max (if sq then 255 else 510) (f.resultPin+254)≤64*f.member.group.body.usedWords ∧
      (∀ k : Fin 255, bound C ix (f.member.group.pinRef inv (1+k.val)) (wire parent.group outer (r.first+k.val))=true) ∧
      (sq=false → ∀ k : Fin 255, bound C ix (f.member.group.pinRef inv (256+k.val)) (wire parent.group outer (r.second+k.val))=true) ∧
      (∀ k : Fin 255, bound C ix (parent.group.pinRef outer (r.result+k.val)) (wire f.member.group inv (f.resultPin+k.val))=true) then
    let ⟨act,l,rr,rt,lim,lcheck,rcheck,out⟩ := h
    return ⟨inv,act,bounds,l,rr,rt,lim,lcheck,rcheck,out⟩
  else none

structure FieldSite.Placed {C g i r sq f ix} (u : @FieldSite C g i r sq f ix) (W : Witness C.numWords) : Prop where
  gates : f.member.group.body.LocalHolds (f.member.group.pinVal W u.inv)
  left : ∀ k : Fin 255, Path.ZeroLane W (ix (equation (f.member.group.pinRef u.inv (1+k.val)) (wire g.group i (r.first+k.val))))
  right : sq=false → ∀ k : Fin 255, Path.ZeroLane W (ix (equation (f.member.group.pinRef u.inv (256+k.val)) (wire g.group i (r.second+k.val))))
  result : ∀ k : Fin 255, Path.ZeroLane W (ix (equation (g.group.pinRef i (r.result+k.val)) (wire f.member.group u.inv (f.resultPin+k.val))))
  values : ∃ p c, ChordFrame.ProductConnection f.chip sq p r.first r.second r.result c ∧ BinaryWords.Toom.SquareCalls f.chip c ∧
    TransferPrf.Same g.group.body (g.group.pinVal W i) p ∧ TransferPrf.Same f.member.group.body (f.member.group.pinVal W u.inv) c

theorem FieldSite.place {C g i r sq f ix} (u : @FieldSite C g i r sq f ix) {W : Witness C.numWords} {p c}
    (args : ChordFrame.ProductConnection f.chip sq p r.first r.second r.result c)
    (calls : BinaryWords.Toom.SquareCalls f.chip c)
    (parent : TransferPrf.Same g.group.body (g.group.pinVal W i) p)
    (child : TransferPrf.Same f.member.group.body (f.member.group.pinVal W u.inv) c) : u.Placed W := by
  have space := u.space
  refine ⟨?_,?_,?_,?_,⟨p,c,args,calls,parent,child⟩⟩
  · intro e
    have same := localEq u.bounds child
    rw [same .a e,same .b e,same .c e]
    exact (f.body ▸ args.holds : f.member.group.body.LocalHolds c) e
  · intro k
    apply NoteParent.copied (u.left k)
    have enough : 255≤64*f.member.group.body.usedWords := by cases sq <;> simp at space <;> omega
    have eqn := (child (1+k.val) (by have := k.isLt;omega)).trans
      ((args.left k).trans (parent _ (by have := k.isLt;have := u.leftSpace;omega)).symm)
    simpa only [ChipGroup.pinVal,wire,eval,Bool.xor_false] using eqn
  · intro notSquare k
    apply NoteParent.copied (u.right notSquare k)
    have enough : 510≤64*f.member.group.body.usedWords := by simpa [notSquare] using (Nat.le_max_left _ _).trans space
    have eqn := (child (256+k.val) (by have := k.isLt;omega)).trans
      ((args.right notSquare k).trans (parent _ (by have := k.isLt;have := u.rightSpace;omega)).symm)
    simpa only [ChipGroup.pinVal,wire,eval,Bool.xor_false] using eqn
  · intro k
    apply NoteParent.copied (u.result k)
    have eqn := (parent (r.result+k.val) (by have := k.isLt;have := u.retSpace;omega)).trans
      ((args.output k).symm.trans ((f.resultBit c k).trans (child _ (by have := k.isLt;omega)).symm))
    simpa only [ChipGroup.pinVal,wire,eval,Bool.xor_false] using eqn

theorem FieldSite.Placed.transport {C g i r sq f ix} {u : @FieldSite C g i r sq f ix} {old W : Witness C.numWords}
    (prior : u.Placed old)
    (parent : TransferPrf.Same g.group.body (g.group.pinVal W i) (g.group.pinVal old i))
    (child : TransferPrf.Same f.member.group.body (f.member.group.pinVal W u.inv) (f.member.group.pinVal old u.inv)) : u.Placed W := by
  obtain ⟨p,c,args,calls,caller,field⟩ := prior.values
  exact u.place args calls (fun k hk => (parent k hk).trans (caller k hk)) (fun k hk => (child k hk).trans (field k hk))

abbrev jobSite {C params width ix b ch ports} (a : @WindowPlacement C params width ix b ch ports) (f : Fields C)
    (indices : Bool → PortIndex) {embedded} (v : FieldJob width embedded) :=
  let child := ch (cached v.val.1)
  FieldSite child.member (a.inv v.val.1) (child.factors v.val.2) (isSquare v.val.2) (f (isSquare v.val.2)) (indices (cached v.val.1))

structure FieldPlacement {C params width ix b ch ports} (a : @WindowPlacement C params width ix b ch ports) (f : Fields C)
    (indices : Bool → PortIndex) (embedded : Bool) where
  callCount : ∀ j : WindowJob width, (ch (cached j)).chip.calls.size=if embedded && !cached j then 2 else 3
  listed : ∀ (j : WindowJob width) r, called embedded j r=true → (ch (cached j)).chip.calls.any
    (fun c => c.callee==(f (isSquare r)).chip.body.name && c.retPin==((ch (cached j)).factors r).result)
  site : ∀ v : FieldJob width embedded, jobSite a f indices v
  unique : Function.Injective fun v => ((f (isSquare v.val.2)).member.group.wordBase,(site v).inv)
  separate : ∀ sq cache, (f sq).member.group.wordBase≠(ch cache).member.group.wordBase
  fixed : ∀ sq i, (f sq).member.group.wordBase≠(b.use i).frame.member.group.wordBase ∧
    (f sq).member.group.wordBase≠(b.use i).parent.group.wordBase

private def childAddresses (uses : Array ChildUse) : Std.HashMap (Nat × Nat × Nat) Nat :=
  uses.foldl (fun m use => m.insert (use.parent.wordBase,use.parentIndex,use.site.retPin) use.childIndex) {}

def fieldPlacement? {C params width ix b ch ports} (a : @WindowPlacement C params width ix b ch ports)
    (f : Fields C) (indices : Bool → PortIndex) (embedded : Bool) (uses : Array ChildUse) :
    Option (FieldPlacement a f indices embedded) := do
  let bounds : PLift (∀ sq, (f sq).member.group.body.checkPinBounds=true) ←
    if h : ∀ sq, (f sq).member.group.body.checkPinBounds=true then some ⟨h⟩ else none
  let address := childAddresses uses
  let atSite (j : WindowJob width) (r : Fin 3) :
      Option ((h : called embedded j r=true) → jobSite a f indices ⟨(j,r),h⟩) := do
    let g := ch (cached j)
    let pins := g.factors r
    if has : called embedded j r=true then
      let inv ← address[(g.member.group.wordBase,a.inv j,pins.result)]?
      let found ← fieldSite? g.member (a.inv j) pins (isSquare r) (f (isSquare r)) (indices (cached j)) inv (bounds.down _)
      return fun _ => found
    else return fun h => (has h).elim
  let read ← collectFin? (n:=9) fun i => collectFin? (n:=count width-1) fun n => collectFin? (atSite (i,n))
  let site (v : FieldJob width embedded) : jobSite a f indices v := read v.val.1.1 v.val.1.2 v.val.2 v.property
  let unique ← uniqueAddresses? (FieldJob.all width embedded) FieldJob.covers (fun v => ((f (isSquare v.val.2)).member.group.wordBase,(site v).inv))
  if ok : (∀ sq cache, (f sq).member.group.wordBase≠(ch cache).member.group.wordBase) ∧
      (∀ sq i, (f sq).member.group.wordBase≠(b.use i).frame.member.group.wordBase ∧
        (f sq).member.group.wordBase≠(b.use i).parent.group.wordBase) ∧
      (∀ j : WindowJob width, (ch (cached j)).chip.calls.size=if embedded && !cached j then 2 else 3) ∧
      (∀ (j : WindowJob width) r, called embedded j r=true → (ch (cached j)).chip.calls.any
        (fun c => c.callee==(f (isSquare r)).chip.body.name && c.retPin==((ch (cached j)).factors r).result)=true) then
    return ⟨ok.2.2.1,ok.2.2.2,site,unique.down,ok.1,ok.2.1⟩
  else none

theorem FieldPlacement.install {C params width ix b ch ports a f indices embed}
    (p : @FieldPlacement C params width ix b ch ports a f indices embed)
    {pub : Witness C.publicWords} (old : Witness C.numWords) (oldPublic : C.toInstance.PublicHolds pub old)
    (words : checkWords C.numWords C.publicWords C.groups.toList)
    (parents : ∀ i, (b.use i).Placed old) (windows : a.Holds old) :
    ∃ W, C.toInstance.PublicHolds pub W ∧ (∀ i, (b.use i).Placed W) ∧ a.Holds W ∧
      (∀ v, (p.site v).Placed W) ∧ ∀ g∈C.groups.toList, ∀ i<g.invocations,
        (∀ v : FieldJob width embed, ((f (isSquare v.val.2)).member.group.wordBase,(p.site v).inv)≠(g.wordBase,i)) →
        ∀ k≤64*g.body.usedWords, g.pinVal W i k=g.pinVal old i k := by
  let parent j := (windows j).2.2.2.choose
  have produce (v : FieldJob width embed) :=
    let z := (windows v.val.1).2.2.2.choose_spec.1 v.val.2
    (f (isSquare v.val.2)).make (w:=parent v.val.1) z.choose_spec.choose_spec.1
      z.choose_spec.choose_spec.2.1 z.choose_spec.choose_spec.2.2
  obtain ⟨W,pub,read,keep⟩ := installBatch old oldPublic words (FieldJob.all width embed) FieldJob.covers
    (fun v => (f (isSquare v.val.2)).member.group) (fun v => (p.site v).inv)
    (fun v => (produce v).choose) (fun v => (f (isSquare v.val.2)).member.member) (fun v => (p.site v).active)
    p.unique (fun v => (produce v).choose_spec.1.unit)
  have unchanged g (hm : g∈C.groups.toList) i (hi : i<g.invocations) (miss : ∀ sq, (f sq).member.group.wordBase≠g.wordBase) :=
    keep g hm i hi (fun v eqn => miss (isSquare v.val.2) (congrArg Prod.fst eqn))
  have fixed i := unchanged _ (b.use i).frame.member.member _ (b.use i).active (fun sq => (p.fixed sq i).1)
  have curve j := unchanged _ (ch (cached j)).member.member _ (a.active j) (fun sq => p.separate sq (cached j))
  refine ⟨W,pub,fun i => (parents i).transport (unchanged _ (b.use i).parent.member _ (b.use i).parentActive
    (fun sq => (p.fixed sq i).2)) (fixed i),a.transport windows fixed curve,?_,keep⟩
  intro v
  exact (p.site v).place (produce v).choose_spec.1 (produce v).choose_spec.2
    (fun k hk => (curve v.val.1 k hk).trans ((windows v.val.1).2.2.2.choose_spec.2 k hk)) (read v)

def FieldPlacement.onOpening? {C params width ix b ch ports a f indices embed}
    (p : @FieldPlacement C params width ix b ch ports a f indices embed)
    (m : TransferInputs.Members C) {hash roots constants} {path : Path.CertifiedPaths C m.groups hash roots constants}
    {prf} {note : GroupMember C} {nd kd cm l idx slots copies}
    (motion : TransferInputs.OpeningMotion path prf note.group nd kd cm l idx slots copies)
    (prior : ∀ {s t}, RecoveryJoinSplit.transferRules RecoveryJoinSplit.Orchard.parameters s t →
      ∃ old, TransferInputs.OpeningWitness path prf note.group nd kd cm l idx slots copies s t old ∧
        (∀ i, (b.use i).Placed old) ∧ a.Holds old) :
    Option (PLift (∀ {s t}, RecoveryJoinSplit.transferRules RecoveryJoinSplit.Orchard.parameters s t →
      ∃ W, TransferInputs.OpeningWitness path prf note.group nd kd cm l idx slots copies s t W ∧
        (∀ i, (b.use i).Placed W) ∧ a.Holds W ∧ ∀ v, (p.site v).Placed W)) := do
  if ok : checkWords C.numWords C.publicWords C.groups.toList ∧
      (∀ sq, ∀ g∈TransferInputs.openingGroups path prf note.group, (f sq).member.group.wordBase≠g.wordBase) then
    return ⟨by
      intro s t valid
      obtain ⟨old,opening,parents,curve⟩ := prior valid
      obtain ⟨W,pub,fixed,steps,fields,keep⟩ := p.install old opening.1.rest.publicBytes ok.1 parents curve
      have now := motion valid opening pub (fun g hg i hi => keep g (TransferInputs.openingMember m path prf note hg)
        i hi (fun v e => ok.2 (isSquare v.val.2) g hg (congrArg Prod.fst e)))
      exact ⟨W,now,fixed,steps,fields⟩⟩
  else none

end Ironwood.R1CS.Circuit.JoinSplit.FixedLookup
