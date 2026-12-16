import Proofs.Curve.VariableBase.Fields

namespace Ironwood.R1CS.Circuit.JoinSplit.VariableBase.GLV.Products
open PointFrame PositionalPorts PoseidonProof RecoveryJoinSplit RecoveryBlake2 CompiledWitness FixedLookup
local instance : NeZero baseModulus := ⟨by decide⟩
set_option maxRecDepth 8192
set_option maxHeartbeats 800000

structure Values (r : Call) (w : Nat → Bool) (x y : F) : Prop where
  left : match r.first with | some a => Reads w a x | none => x=(zeta:F)
  right : Reads w r.second y
  out : Reads w r.result (x*(if r.sq then x else y))

def Site.Placed {C g i r f ix} (u : @Site C g i r f ix) (W : Witness C.numWords) :=
  ∃ w x y c, Values r w x y ∧
    ChordFrame.ProductConnection f.chip r.sq (bus x y (x*(if r.sq then x else y))) 0 255 510 c ∧
    TransferPrf.Same g.group.body (g.group.pinVal W i) w ∧
    TransferPrf.Same f.member.group.body (f.member.group.pinVal W u.inv) c

abbrev Index := Fin 2 × Fin 17
def list := (List.finRange 2).product (List.finRange 17)
theorem all (v : Index) : v∈list := List.mem_product.mpr ⟨List.mem_finRange _,List.mem_finRange _⟩

structure Plan {C} (a : Batch C) where
  fields : Fields C
  site : ∀ v : Index, Site a.caller v.1.val (schedule v.2) (fields (schedule v.2).sq) a.ops.ix
  unique : Function.Injective fun v : Index => ((fields (schedule v.2).sq).member.group.wordBase,(site v).inv)

def load? {C} (a : Batch C) (f : Fields C) (layout : Tuned.Placement C) : Option (Plan a) := do
  let read ← collectFin? (n:=2) fun i => collectFin? (n:=17) fun j => do
    let r := schedule j
    let c ← a.ops.atPin i.val r.result
    locate? a.caller i.val r (f r.sq) a.ops.ix c.childIndex layout
  let dest (v : Index) := read v.1 v.2
  let distinct ← uniqueAddresses? list all (fun v => ((f (schedule v.2).sq).member.group.wordBase,(dest v).inv))
  return ⟨f,dest,distinct.down⟩

def Plan.loc {C a} (p : @Plan C a) (v : Index) : Invocation :=
  ⟨(p.fields (schedule v.2).sq).member.group,(p.site v).inv⟩

def Plan.writes {C a} (p : @Plan C a) := list.map p.loc
def Plan.Placed {C a} (p : @Plan C a) (W : Witness C.numWords) := ∀ v, (p.site v).Placed W

theorem Plan.install {C a} (p : @Plan C a) {s t} {valid : transferRules Orchard.parameters s t}
    {pub : Witness C.publicWords} {old : Witness C.numWords} (publicOld : C.toInstance.PublicHolds pub old)
    (words : checkWords C.numWords C.publicWords C.groups.toList)
    (prior : a.Placed valid old) (apart : Invocation.separate p.writes a.locations) :
    ∃ W, C.toInstance.PublicHolds pub W ∧ p.Placed W ∧ Invocation.Untouched p.writes old W := by
  obtain ⟨raw,r,read⟩ := prior
  choose x y ok using (fun v : Index => ready (r v.1).toComplete v.2)
  have produce (v : Index) :=
    let b := busReads (x v) (y v) (x v*(if (schedule v.2).sq then x v else y v))
    (p.fields (schedule v.2).sq).make b.1 b.2.1 b.2.2
  obtain ⟨W,wp,pins,keep⟩ := installBatch old publicOld words list all
    (fun v => (p.loc v).group) (fun v => (p.site v).inv) (fun v => (produce v).choose)
    (fun v => (p.fields (schedule v.2).sq).member.member) (fun v => (p.site v).live)
    p.unique (fun v => (produce v).choose_spec.1.unit)
  have stable : Invocation.Untouched p.writes old W := fun v hv miss => keep _ hv.1 _ hv.2
    (fun j => miss _ (List.mem_map.mpr ⟨j,all _,rfl⟩))
  refine ⟨W,wp,fun v => ⟨_,x v,y v,_,⟨(ok v).1,(ok v).2.1,(ok v).2.2⟩,(produce v).choose_spec.1,?_,pins v⟩,stable⟩
  let u : Job := (v.1,.caller)
  have preserved := stable (a.atJob u) ⟨a.caller.member,a.live u⟩
    (Invocation.outsideOfSeparate apart (List.mem_map.mpr ⟨u,every _,rfl⟩))
  exact fun k hk => (preserved k hk).trans (read u k hk)

theorem Plan.Placed.move {C a} {p : @Plan C a} {W U} (h : p.Placed W)
    (stable : ∀ v, (p.loc v).Kept W U)
    (caller : ∀ i, (a.atJob (i,.caller)).Kept W U) : p.Placed U := by
  intro v
  obtain ⟨w,x,y,c,vals,link,par,ch⟩ := h v
  exact ⟨w,x,y,c,vals,link,fun k hk => (caller v.1 k hk).trans (par k hk),
    fun k hk => (stable v k hk).trans (ch k hk)⟩

end Ironwood.R1CS.Circuit.JoinSplit.VariableBase.GLV.Products
