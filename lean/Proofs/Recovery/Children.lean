import Proofs.Curve.FixedBase.BlindingSquares
import Proofs.Curve.FixedBase.BlindingBatch
import Proofs.Hash.Sinsemilla.Sequential.Batch
import Proofs.Curve.VariableBase.Loop.Placement
import Proofs.Curve.VariableBase.Wires
import Proofs.Curve.VariableBase.Recipient
import Proofs.Transaction.Notes.PrivateChildren
import Proofs.Hash.Poseidon.Arithmetic.Opening

/-! The public prefix, transaction frames and their callees must be
constructed on one assignment. These addresses refer to the same
compiled circuit as the transfer reader. -/
namespace Ironwood.Recovery
open R1CS R1CS.Circuit R1CS.Circuit.JoinSplit RecoveryJoinSplit
open PoseidonProof TransferInputs CompiledWitness FixedLookup PointFrame

/-- The two nullifier permutations share the checked round schedule, the
transaction's input frames and a single index of physical copy lanes. -/
structure Nullifiers (C : ChipCircuit) (g : RootGroups) (ports : RecoveryBlake2.PortIndex) where
  schedule : Schedule
  model : schedule.check Orchard.parameters
  rounds : RoundBatch C schedule
  parents : PermutationBatch rounds
  links : RoundConnections parents ports
  boundary : boundaryChecks parents g ports
  arithmetic : ArithmeticBatch parents ports
  calls : Array ChildUse
  coverage : arithmetic.covers calls

structure Nullifiers.Installed {C g ports} (n : Nullifiers C g ports) (t : Transfer)
    (W : Witness C.numWords) : Prop where
  rounds : n.rounds.Installed (nullifierInputs t) W
  parents : n.parents.Installed (nullifierInputs t) W
  arithmetic : n.arithmetic.Installed (nullifierInputs t) W
  arguments : n.links.ArgCopies W
  results : n.parents.ReturnCopies ports W
  inputs : NullifierCopies n.parents g ports W

namespace Nullifiers
variable {C g ports} (n : Nullifiers C g ports)

def locations : List Invocation :=
  (roundOrder.map fun j => let a := (n.rounds.frame j).site; ⟨a.group,a.instanceIndex⟩) ++
  ((List.finRange 2).map fun j => ⟨n.parents.member.group,j.val⟩) ++
  ((List.finRange n.arithmetic.count).map fun j => let a := n.arithmetic.job j; ⟨a.writer.member.group,a.inv⟩)

theorem install (t : Transfer) (words : checkWords C.numWords C.publicWords C.groups.toList)
    {pub : Witness C.publicWords} {old : Witness C.numWords} (publicOld : C.toInstance.PublicHolds pub old) :
    ∃ W, C.toInstance.PublicHolds pub W ∧ n.rounds.Installed (nullifierInputs t) W ∧
      n.parents.Installed (nullifierInputs t) W ∧ n.arithmetic.Installed (nullifierInputs t) W ∧
      Invocation.Untouched n.locations old W := by
  obtain ⟨r,rp,rs,kr⟩ := n.rounds.install (nullifierInputs t) old publicOld words
  obtain ⟨p,pp,rs,ps,kp⟩ := n.parents.installExact _ r rp rs words
  obtain ⟨W,pu,rs,ps,cs,kc⟩ := n.arithmetic.install pp words rs ps
  refine ⟨W,pu,rs,ps,cs,?_⟩
  unfold locations
  refine Invocation.Untouched.append (mid := p) (Invocation.Untouched.append (mid := r) ?_ ?_) ?_
  · exact Invocation.Untouched.batch _ roundCoverage _ kr
  · exact Invocation.Untouched.batch _ List.mem_finRange _ kp
  · exact Invocation.Untouched.batch _ List.mem_finRange _ kc

end Nullifiers

/-- All nine fixed-base invocations read their scalar from the existing
assignment. Each window and arithmetic child has its own compiled address. -/
structure FixedBases (C : ChipCircuit) (ports : RecoveryBlake2.PortIndex) where
  params : JoinSplit.Parameters
  certified : ParameterCheck.check params 8 true
  scalars : ScalarBatch C params 8 ports
  children : Children C
  windows : WindowPlacement scalars children ports
  fields : Fields C
  products : FieldPlacement windows fields (fun _ => ports) true

namespace FixedBases
variable {C ports} (b : FixedBases C ports)

def caller (i : Fin 9) : Invocation := ⟨(b.scalars.use i).parent.group,(b.scalars.use i).caller⟩
def scalar (i : Fin 9) : Invocation := ⟨(b.scalars.use i).frame.member.group,(b.scalars.use i).inv⟩
def window (j : WindowJob 8) : Invocation := ⟨(b.children (cached j)).member.group,b.windows.inv j⟩
def product (v : FieldJob 8 true) : Invocation :=
  ⟨(b.fields (isSquare v.val.2)).member.group,(b.products.site v).inv⟩

def writes := (List.finRange 9).map b.scalar ++ (allJobs 8).map b.window ++ (FieldJob.all 8 true).map b.product
def locations := b.writes ++ (List.finRange 9).map b.caller

structure Installed (W : Witness C.numWords) : Prop where
  scalars : ∀ i, (b.scalars.use i).Placed W
  windows : b.windows.Holds W
  products : ∀ v, (b.products.site v).Placed W

theorem install (words : checkWords C.numWords C.publicWords C.groups.toList)
    {pub : Witness C.publicWords} {old : Witness C.numWords} (publicOld : C.toInstance.PublicHolds pub old) :
    ∃ W, C.toInstance.PublicHolds pub W ∧ b.Installed W ∧ Invocation.Untouched b.writes old W := by
  obtain ⟨u,up,scalars,ku⟩ := b.scalars.install b.certified (by decide) old publicOld words
  obtain ⟨v,vp,scalars,windows,kv⟩ := b.windows.install (by decide) u up words scalars
  obtain ⟨W,pu,scalars,windows,fields,kw⟩ := b.products.install v vp words scalars windows
  exact ⟨W,pu,⟨scalars,windows,fields⟩,
    ((Invocation.Untouched.batch _ List.mem_finRange b.scalar ku).append
      (Invocation.Untouched.batch _ everyJob b.window kv)).append
      (Invocation.Untouched.batch _ FieldJob.covers b.product kw)⟩

theorem Installed.move {b : FixedBases C ports} {W U} (h : b.Installed W)
    (stable : ∀ v∈b.locations, v.Active C → v.Kept W U) : b.Installed U := by
  have writes := fun v hv => stable v (List.mem_append_left _ hv)
  have first := fun v hv => writes v (List.mem_append_left _ hv)
  have scalar i := first (b.scalar i) (List.mem_append_left _ (List.mem_map.mpr ⟨i,List.mem_finRange _,rfl⟩))
    ⟨(b.scalars.use i).frame.member.member,(b.scalars.use i).active⟩
  have window j := first (b.window j) (List.mem_append_right _ (List.mem_map.mpr ⟨j,everyJob _,rfl⟩))
    ⟨(b.children (cached j)).member.member,b.windows.active j⟩
  refine ⟨fun i => (h.scalars i).transport ?_ (scalar i),b.windows.transport h.windows scalar window,
    fun v => (h.products v).transport (window v.val.1) ?_⟩
  · exact stable (b.caller i) (List.mem_append_right _ (List.mem_map.mpr ⟨i,List.mem_finRange _,rfl⟩))
      ⟨(b.scalars.use i).parent.member,(b.scalars.use i).parentActive⟩
  · exact writes (b.product v) (List.mem_append_right _ (List.mem_map.mpr ⟨v,FieldJob.covers _,rfl⟩))
      ⟨(b.fields (isSquare v.val.2)).member.member,(b.products.site v).active⟩

end FixedBases
open VariableBase

def keyLayout (g : RootGroups) : KeyParent.Layout := ⟨g.pins.externalIvk,g.pins.internalIvk⟩

structure ChildPlan {C : ChipCircuit} (m : Members C) (note : GroupMember C) (cm : Nat)
    (ports : RecoveryBlake2.PortIndex) where
  fixed : FixedBases C ports
  points : PrivateChildren.Batch m fixed.fields ports
  squares : Blinding.Squares m note cm (fixed.fields true) ports
  variableBase : GLV.Batch C
  chain : GLV.Chain variableBase
  blind : Blinding.Batch chain.sums.net
  args : chain.sums.checkArgs
  recipient : variableBase.checkRecipient m.groups ports
  nf : Nullifiers C m.groups ports

namespace ChildPlan
variable {C : ChipCircuit} {m : Members C} {note : GroupMember C} {cm ports} (b : ChildPlan m note cm ports)

variable (hashes : PositionalPorts.CachedDouble.Batch C)

def afterHashes := b.chain.locations ++ (b.fixed.writes ++ b.nf.locations)
def afterBlinding := hashes.writes ++ b.afterHashes
def afterSquares := b.blind.locations ++ b.afterBlinding hashes
def writes := b.points.locations ++ (b.squares.locations ++ b.afterSquares hashes)

def Apart (groups : List ChipGroup) : Prop :=
  Invocation.separate b.chain.sums.writes b.variableBase.locations ∧
  Invocation.separate b.chain.loops.writes b.chain.sums.locations ∧
  Invocation.separate b.chain.fields.writes (b.chain.sums.locations ++ b.chain.loops.writes) ∧
  Invocation.separate b.nf.locations b.fixed.locations ∧
  Invocation.separate (b.fixed.writes ++ b.nf.locations) b.chain.locations ∧
  Invocation.separate b.afterHashes hashes.writes ∧
  Invocation.separate (b.afterBlinding hashes) b.blind.locations ∧
  Invocation.separate (b.afterSquares hashes) b.squares.locations ∧
  Invocation.separate (b.squares.locations ++ b.afterSquares hashes) b.points.locations ∧
  (b.writes hashes).all (fun v => groups.all fun g => v.group.wordBase != g.wordBase) = true

instance (groups : List ChipGroup) : Decidable (b.Apart hashes groups) := by unfold Apart; infer_instance

structure Installed {s t} (valid : transferRules Orchard.parameters s t) (W : Witness C.numWords) : Prop where
  points : ∀ v, (b.points.dest v).Placed W
  squares : ∀ j, (b.squares.dest j).Placed W
  additions : b.blind.Placed s t W
  variableBase : b.chain.Placed valid W
  recipients : b.variableBase.RecipientCopies m.groups ports W
  fixed : b.fixed.Installed W
  permutations : b.nf.Installed t W

private theorem stable {xs ys} {W U : Witness C.numWords} (keep : Invocation.Untouched xs W U)
    (apart : Invocation.separate xs ys) : ∀ v∈ys, v.Active C → v.Kept W U :=
  fun v hv act => keep v act (Invocation.outsideOfSeparate apart hv)

set_option maxHeartbeats 800000 in
theorem install {hash constants} {path : Path.CertifiedPaths C m.groups hash ports constants}
    {prf nd kd slots}
    (motion : OpeningMotion path prf note.group nd kd cm (keyLayout m.groups) ports slots ports)
    (words : checkWords C.numWords C.publicWords C.groups.toList)
    (apart : b.Apart hashes (openingGroups path prf note.group))
    {s t old} (valid : transferRules Orchard.parameters s t)
    (prior : OpeningWitness path prf note.group nd kd cm (keyLayout m.groups) ports slots ports s t old)
    (values : PositionalPorts.CachedDouble.Values) (unit : ∀ q j, values q j 0=true) :
    ∃ W, OpeningWitness path prf note.group nd kd cm (keyLayout m.groups) ports slots ports s t W ∧ b.Installed valid W ∧
      hashes.Written values W := by
  obtain ⟨sums,loops,fields,nf,fixed,hashApart,blindApart,squareApart,chain,base⟩ := apart
  obtain ⟨u,up,points,ku⟩ := b.points.install words valid prior.1.rest.publicBytes prior.2.1 prior.2.2.1
  obtain ⟨_,sp,ks,squares⟩ := b.squares.install
    (Blinding.ready prior.1.keyFrame.fields prior.1.notes.args prior.2.1) up words
  obtain ⟨_,ap,added,ka⟩ := b.blind.install s t sp words
  obtain ⟨z,zp,pins,kz⟩ := hashes.install words ap values unit
  obtain ⟨v,vp,variableBase,kv⟩ := b.chain.install valid z zp words ⟨sums,loops,fields⟩
  obtain ⟨w,wp,scalars,kw⟩ := b.fixed.install words vp
  obtain ⟨W,pu,rs,ps,cs,kn⟩ := b.nf.install t words wp
  have rest := kv.append (kw.append kn)
  have afterAdds := kz.append rest
  have afterSq := ka.append afterAdds
  have later := ks.append afterSq
  have preserved (g) (hg : g∈openingGroups path prf note.group) : TransferPrf.Preserved old W g := by
    intro i hi
    apply ku.append later ⟨g,i⟩ ⟨openingMember m path prf note hg,hi⟩
    intro a ha e
    exact (bne_iff_ne.mp (List.all_eq_true.mp (List.all_eq_true.mp base a ha) g hg)) (congrArg Prod.fst e)
  have cached := squares W (fun j => preserved _ (by
    change (Blinding.site m.groups note.group cm (Blinding.cached j)).fixed.group ∈ _
    cases Blinding.cached j with
    | view b => cases b <;> simp [Blinding.site,FixedLookup.Caller.view,openingGroups,KeyParent.carriers]
    | note => simp [Blinding.site,FixedLookup.Caller.note,openingGroups,KeyParent.carriers]
    | nf => simp [Blinding.site,FixedLookup.Caller.nullifier,openingGroups]))
    (stable afterSq squareApart)
  have now := motion valid prior pu preserved
  have links := b.nf.links.copies pu.2.2.1 rs ps
  have glv := variableBase.move (stable (kw.append kn) fixed)
  refine ⟨W,now,⟨fun j => (points j).transport ?_ ?_,cached,added.move (stable afterAdds blindApart),
    glv,glv.1.digits.recipient now.2.1 b.recipient,
    scalars.move (stable kn nf),rs,ps,cs,links.1,links.2,ps.boundary now.2.1 now.2.2.1 b.nf.model b.nf.boundary⟩,
    pins.move rest hashApart⟩
  · refine later ⟨(PrivateChildren.owner m j.2.1).group,j.1.val⟩
      ⟨(PrivateChildren.owner m j.2.1).member,b.points.active j⟩ ?_
    intro a ha e
    have hm : (PrivateChildren.owner m j.2.1).group ∈ openingGroups path prf note.group := by
      unfold PrivateChildren.owner
      split <;> simp [openingGroups]
    exact (bne_iff_ne.mp (List.all_eq_true.mp
      (List.all_eq_true.mp base a (List.mem_append_right _ ha)) _ hm)) (congrArg Prod.fst e)
  · exact stable later chain _ (List.mem_map.mpr ⟨j,PrivateChildren.every _,rfl⟩)
      ⟨(b.fixed.fields (PrivateChildren.square j.2.2)).member.member,(b.points.dest j).active⟩

end ChildPlan
end Ironwood.Recovery
