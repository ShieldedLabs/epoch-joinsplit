import Proofs.Transaction.Membership.Connections
import Proofs.Transaction.Assembly.Placement

namespace Ironwood.R1CS.Circuit.JoinSplit.Path
open HashBased RecoveryJoinSplit CompiledWitness

structure Placement (C : ChipCircuit) where
  path : ChipGroup
  hash : ChipGroup
  pathMember : path∈C.groups.toList
  hashMember : hash∈C.groups.toList
  different : path.wordBase≠hash.wordBase
  pathCount : 2≤path.invocations
  hashCount : 66≤hash.invocations
  pathSpace : 25729≤64*path.body.usedWords
  hashSpace : 11904≤64*hash.body.usedWords
  pathBound : path.body.checkPinBounds
  hashBound : hash.body.checkPinBounds

private def coordinateFor (t : Transfer) (side : Fin 2) :=
  (openInput Orchard.parameters (keys Orchard.parameters t.spendingKey) (t.inputs side).toInputNote).cmx

/-- Properties on the actual 64-bit packed witness, rather than separate pin
functions chosen for each frame. -/
structure Placed (C : ChipCircuit) (p : Placement C) (s : Statement) (t : Transfer)
    (W : Witness C.numWords) : Prop where
  path : ∀ side : Fin 2, p.path.body.LocalHolds (p.path.pinVal W side.val)
  children : ∀ (side : Fin 2) (j : Fin 33), p.hash.body.LocalHolds (p.hash.pinVal W (hashInvocation side.val j))
  data : ∀ side : Fin 2, PathValues (p.path.pinVal W side.val) (coordinateFor t side) (t.inputs side) s.anchor
  compressionInputs : ∀ (side : Fin 2) (j : Fin 33), Reduction.Agree 897
    (hashInputs (treeContext j) (childMessage (coordinateFor t side) (t.inputs side) j))
    (p.hash.pinVal W (hashInvocation side.val j))
  copies : ∀ side : Fin 2, Connections (p.path.pinVal W side.val) (fun j => p.hash.pinVal W (hashInvocation side.val j))

private theorem transportData {w z cmx i anchor} (data : PathValues w cmx i anchor) (keep : Reduction.Agree 25729 z w) :
    PathValues z cmx i anchor := by
  refine ⟨(keep 0 (by decide)).trans data.unit,fun k => (keep _ (by omega)).trans (data.cm k),
    fun k => (keep _ (by omega)).trans (data.rho k),fun k => (keep _ (by omega)).trans (data.amount k),
    fun k => (keep _ (by omega)).trans (data.root k),fun j => (keep _ (by dsimp [direction];omega)).trans (data.dir j),
    fun j k => (keep _ (by dsimp [node];omega)).trans (data.current j k),
    fun j k => (keep _ (by dsimp [sibling,node];omega)).trans (data.adjacent j k),
    fun j k => (keep _ (by dsimp [left,node];omega)).trans (data.selected j k)⟩

private theorem transportCopies {w h z f} (c : Connections w h) (path : Reduction.Agree 25729 z w)
    (children : ∀ j : Fin 33, Reduction.Agree 11905 (f j) (h j)) : Connections z f := by
  refine ⟨fun k => ?_,fun k => ?_,fun j k => ?_,fun j k => ?_,fun j k => ?_⟩
  · rw [children 0 _ (by omega),c.oldCmx k,path _ (by omega)]
  · rw [children 0 _ (by omega),c.oldRho k,path _ (by omega)]
  · rw [children j.succ _ (by omega),c.first j k,path _ (by dsimp [left,node];omega)]
  · rw [children j.succ _ (by omega),c.second j k,path (node j.val+k.val) (by dsimp [node];omega),
      path (sibling j.val+k.val) (by dsimp [sibling,node];omega),path (left j.val+k.val) (by dsimp [left,node];omega)]
  · exact ((children j _ (by dsimp [Blake3.Aligned.outputPin];omega)).trans (c.returned j k)).trans
      (path _ (by dsimp [node];omega)).symm

private theorem assignedHolds {b : ChipBody} {w z : Nat → Bool} (sat : b.LocalHolds w) (checks : b.checkPinBounds)
    (same : ∀ p≤64*b.usedWords, z p=w p) : b.LocalHolds z := by
  intro e
  rw [localEq checks same .a,localEq checks same .b,localEq checks same .c]
  exact sat e

/-- Install both authentication paths and their 66 complete BLAKE3 frame
invocations for a particular opening. The packed statement and all
parent/child payload and digest copy lanes agree on this one assignment. -/
theorem installTransferPaths {C : ChipCircuit} (p : Placement C) (size : C.publicWords=26)
    (words : checkWords C.numWords C.publicWords C.groups.toList)
    (writer : ParentWriter p.path.body) (d : ChipDef) (abi : Blake3.Aligned.checkChip {d with body := p.hash.body})
    (hashWriter : Blake3.Aligned.checkWitness p.hash.body)
    {s : Statement} {t : Transfer} (opening : transferRules Orchard.parameters s t) (others : Values) :
    ∃ W : Witness C.numWords, C.toInstance.PublicHolds (Public.packFor size s.encode) W ∧ Placed C p s t W := by
  classical
  let frame := {d with body := p.hash.body}
  have make (side : Fin 2) : Nonempty (TreeFrames p.path.body frame (coordinateFor t side) (t.inputs side) s.anchor) :=
    completePath writer abi hashWriter _ _ _ (opening.2.2 side).2.2.2.2.1
  let f (side : Fin 2) := (make side).some
  let v : Values := fun g i =>
    if g.wordBase=p.path.wordBase ∧ i<2 then (f (Fin.ofNat 2 i)).path
    else if g.wordBase=p.hash.wordBase ∧ i<66 then ((f (Fin.ofNat 2 (i/33))).children (Fin.ofNat 33 (i%33))).values
    else others g i
  let pub := Public.packFor size s.encode
  let W := assemble C pub v
  have pos : 0<C.publicWords := by omega
  have unit : pub.bit 0 0=true := TransferProof.statementUnit size s
  have pathAt (side : Fin 2) : v p.path side.val=(f side).path := by
    simp only [v,ite_eq_left (show p.path.wordBase=p.path.wordBase ∧ side.val<2 from ⟨rfl,side.isLt⟩)]
    exact congrArg (fun j => (f j).path) (Fin.ext (Nat.mod_eq_of_lt side.isLt))
  have hashAt (side : Fin 2) (j : Fin 33) :
      v p.hash (hashInvocation side.val j)=((f side).children j).values := by
    have div : (33*side.val+j.val)/33=side.val := by omega
    have modEq : (33*side.val+j.val)%33=j.val := by omega
    unfold v hashInvocation
    rw [ite_eq_right (show ¬(p.hash.wordBase=p.path.wordBase ∧ 33*side.val+j.val<2) from fun h => p.different h.1.symm),
      ite_eq_left (show p.hash.wordBase=p.hash.wordBase ∧ 33*side.val+j.val<66 from ⟨rfl,by omega⟩),div,modEq]
    have h₂ : Fin.ofNat 2 side.val=side := Fin.ext (Nat.mod_eq_of_lt side.isLt)
    have h₃ : Fin.ofNat 33 j.val=j := Fin.ext (Nat.mod_eq_of_lt j.isLt)
    rw [h₂,h₃]
  have lp (side : Fin 2) (k : Nat) (small : k≤64*p.path.body.usedWords) :
      p.path.pinVal W side.val k=(f side).path k := by
    have bound := p.pathCount
    exact (pin words unit pos p.pathMember (by omega) small ((pathAt side) ▸ (f side).data.unit)).trans (congrFun (pathAt side) _)
  have lh (side : Fin 2) (j : Fin 33) (k : Nat) (small : k≤64*p.hash.body.usedWords) :
      p.hash.pinVal W (hashInvocation side.val j) k=((f side).children j).values k := by
    have bound := p.hashCount
    exact (pin words unit pos p.hashMember (by dsimp [hashInvocation];omega) small
      ((hashAt side j) ▸ ((f side).children j).unit)).trans (congrFun (hashAt side j) _)
  have lpath (side : Fin 2) : Reduction.Agree 25729 (p.path.pinVal W side.val) (f side).path :=
    fun k hk => lp side k (by have := p.pathSpace;omega)
  have lhash (side : Fin 2) (j : Fin 33) :
      Reduction.Agree 11905 (p.hash.pinVal W (hashInvocation side.val j)) ((f side).children j).values :=
    fun k hk => lh side j k (by have := p.hashSpace;omega)
  exact ⟨W,publicHolds _ _ pos (cursorBound words) unit,
    fun side => assignedHolds (f side).holds p.pathBound (lp side),
    fun side j => assignedHolds ((f side).children j).holds p.hashBound (lh side j),
    fun side => transportData (f side).data (lpath side),
    fun side j k hk => (((f side).children j).inputs k hk).trans ((lhash side j k (by omega)).symm),
    fun side => transportCopies (f side).copies (lpath side) (lhash side)⟩

theorem Placed.transport {C p s t W U} (v : Placed C p s t W)
    (path : ∀ (side : Fin 2) k, k≤64*p.path.body.usedWords → p.path.pinVal U side.val k=p.path.pinVal W side.val k)
    (children : ∀ (side : Fin 2) (j : Fin 33) k, k≤64*p.hash.body.usedWords →
      p.hash.pinVal U (hashInvocation side.val j) k=p.hash.pinVal W (hashInvocation side.val j) k) :
    Placed C p s t U := by
  have kp (side : Fin 2) : Reduction.Agree 25729 (p.path.pinVal U side.val) (p.path.pinVal W side.val) :=
    fun _ hk => path side _ (by have := p.pathSpace;omega)
  have kh (side : Fin 2) (j : Fin 33) : Reduction.Agree 11905 (p.hash.pinVal U (hashInvocation side.val j))
      (p.hash.pinVal W (hashInvocation side.val j)) := fun _ hk => children side j _ (by have := p.hashSpace;omega)
  exact ⟨fun side => assignedHolds (v.path side) p.pathBound (path side),
    fun side j => assignedHolds (v.children side j) p.hashBound (children side j),
    fun side => transportData (v.data side) (kp side),
    fun side j k hk => ((v.compressionInputs side j) k hk).trans ((kh side j k (by omega)).symm),
    fun side => transportCopies (v.copies side) (kp side) (kh side)⟩

/-- The supplied transfer, its signed balance, both authentication paths
and the two sets of 33 tree compressions coexist in one compiled assignment. -/
theorem installPathsAndBalance {C : ChipCircuit} (p : Placement C) (size : C.publicWords=26)
    (words : checkWords C.numWords C.publicWords C.groups.toList)
    (writer : ParentWriter p.path.body) (d : ChipDef) (abi : Blake3.Aligned.checkChip {d with body := p.hash.body})
    (hashWriter : Blake3.Aligned.checkWitness p.hash.body) {bal : ChipGroup} (located : bal∈C.groups.toList)
    (active : 0<bal.invocations) (space : 320≤64*bal.body.usedWords) (bounded : bal.body.checkPinBounds)
    (check : checkBalanceBody bal.body) (pad : checkBalancePadding bal.body) (disjoint : p.path≠bal ∧ p.hash≠bal)
    {s : Statement} {t : Transfer} (opening : transferRules Orchard.parameters s t) :
    ∃ W : Witness C.numWords, C.toInstance.PublicHolds (Public.packFor size s.encode) W ∧ Placed C p s t W ∧
      bal.body.LocalHolds (bal.pinVal W 0) ∧
      (∀ j : Fin 2, balanceInput (bal.pinVal W 0) (1+64*j.val)=(t.inputs j).value ∧
        balanceInput (bal.pinVal W 0) (129+64*j.val)=(t.outputs j).value) ∧ balanceInput (bal.pinVal W 0) 257=s.net := by
  obtain ⟨old,pub,trees⟩ := installTransferPaths p size words writer d abi hashWriter opening (fun _ _ _ => true)
  let original : Values := fun g i => g.pinVal old i
  have units (g : ChipGroup) (i : Nat) : original g i 0=true := pub.2.2.1
  obtain ⟨W,prefixOK,sat,amounts,net,preserved⟩ := TransferProof.installTransferBalance size words located active
    space bounded check pad opening original (fun h _ i _ => units h i)
  refine ⟨W,prefixOK,trees.transport (fun side => preserved p.path p.pathMember side.val
    (by have := p.pathCount;omega) (.inl disjoint.1)) (fun side j => preserved p.hash p.hashMember
    (hashInvocation side.val j) (by dsimp [hashInvocation];have := p.hashCount;omega) (.inl disjoint.2)),sat,amounts,net⟩

end Ironwood.R1CS.Circuit.JoinSplit.Path
