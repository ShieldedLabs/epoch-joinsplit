import Proofs.Transaction.Prf.Placement

namespace Ironwood.R1CS.Circuit.JoinSplit.TransferPrf
open RecoveryJoinSplit RecoveryBlake2 PoseidonProof CompiledWitness

structure Groups (C : ChipCircuit) where
  hash : GroupMember C
  base : GroupMember C
  scalar : GroupMember C
  hashDef : ChipDef
  baseDef : ChipDef
  scalarDef : ChipDef

def Groups.compression {C} (g : Groups C) : ChipDef := {g.hashDef with body := g.hash.group.body}
def Groups.reducer {C} (g : Groups C) (b : Bool) := if b then g.base else g.scalar
def Groups.reduceDef {C} (g : Groups C) (b : Bool) : ChipDef :=
  { (if b then g.baseDef else g.scalarDef) with body := (g.reducer b).group.body }

structure Checked {C} (g : Groups C) : Prop where
  hashOK : RecoveryBlake2.check g.compression
  pad : RecoveryBlake2.padding g.hash.group.body
  output : outputBound g.compression
  space : 1664≤64*g.hash.group.body.usedWords
  bounded : g.hash.group.body.checkPinBounds
  count : 16≤g.hash.group.invocations
  reduceOK : ∀ b : Bool, Reduction.check (g.reduceDef b) (if b then baseModulus else scalarModulus)
  reduceSpace : ∀ b : Bool, 1025≤64*(g.reducer b).group.body.usedWords
  reduceBound : ∀ b : Bool, (g.reducer b).group.body.checkPinBounds=true
  reduceCount : ∀ b : Bool, (if b then 5 else 7)≤(g.reducer b).group.invocations
  different : ∀ b : Bool, (g.reducer b).group.wordBase≠g.hash.group.wordBase
  reducersApart : g.base.group.wordBase≠g.scalar.group.wordBase

def Placed {C} (g : Groups C) (s : Statement) (t : Transfer) (W : Witness C.numWords) :=
  ∀ u : Use, Physical g.compression (g.reduceDef u.isBase) (material s t u) u
    (g.hash.group.pinVal W u.first) (g.hash.group.pinVal W (u.first+u.two.toNat))
    ((g.reducer u.isBase).group.pinVal W u.reducerIndex)

private def hashValue {C} {g : Groups C} {s t}
    (f : (u : Use) → Frames g.compression (g.reduceDef u.isBase) (material s t u) u) (i : Nat) : Pins :=
  let u := Use.atHash i
  if u.two=true ∧ i=u.first then (f u).initial else (f u).final

private def values {C} {g : Groups C} {s t}
    (f : (u : Use) → Frames g.compression (g.reduceDef u.isBase) (material s t u) u)
    (old : Values) : Values := fun h i =>
  if h.wordBase=g.hash.group.wordBase then hashValue f i
  else if h.wordBase=g.base.group.wordBase then (f (Use.atReducer true i)).reducer
  else if h.wordBase=g.scalar.group.wordBase then (f (Use.atReducer false i)).reducer
  else old h i

/-- Set all 16 personalized BLAKE2b and 12 reducer invocations from one
transfer's independent key and note material. Every other group's packed
witness values and the entire public prefix are preserved. -/
theorem install {C : ChipCircuit} {g : Groups C} (cert : Checked g) (size : C.publicWords=26)
    (words : checkWords C.numWords C.publicWords C.groups.toList) (s : Statement) (t : Transfer)
    (old : Witness C.numWords) (original : C.toInstance.PublicHolds (Public.packFor size s.encode) old) :
    ∃ W : Witness C.numWords, C.toInstance.PublicHolds (Public.packFor size s.encode) W ∧ Placed g s t W ∧
      ∀ h∈C.groups.toList, ∀ i<h.invocations, h.wordBase≠g.hash.group.wordBase →
        h.wordBase≠g.base.group.wordBase → h.wordBase≠g.scalar.group.wordBase → Same h.body (h.pinVal W i) (h.pinVal old i) := by
  classical
  let f (u : Use) := (construct cert.hashOK cert.pad s t u (cert.reduceOK u.isBase)).some
  let pub := Public.packFor size s.encode
  let v := values f (fun h i => h.pinVal old i)
  let W := assemble C pub v
  have unit : pub.bit 0 0=true := TransferProof.statementUnit size s
  have pos : 0<C.publicWords := by omega
  have read (h : GroupMember C) (i : Nat) (active : i<h.group.invocations) (x : Pins)
      (address : v h.group i=x) (one : x 0=true) : Same h.group.body (h.group.pinVal W i) x := by
    intro p hp
    exact (pin (v:=v) words unit pos h.member active hp (address ▸ one)).trans (congrFun address p)
  refine ⟨W,publicHolds _ _ pos (cursorBound words) unit,?_,?_⟩
  · intro u
    obtain ⟨sameFirst,sameLast,sameRed,hi,ri⟩ := u.schedule
    have last : v g.hash.group (u.first+u.two.toNat)=(f u).final := by
      have diff : ¬(u.two=true ∧ u.first+u.two.toNat=u.first) := by
        rintro ⟨h,e⟩;rw [h] at e;simp at e
      simp only [v,values,↓reduceIte,hashValue,sameLast,ite_eq_right diff]
      exact congrArg (fun j => (f j).final) sameLast
    have first (use : u.two=true) : v g.hash.group u.first=(f u).initial := by
      simp only [v,values,↓reduceIte,hashValue,sameFirst,use,and_self]
      exact congrArg (fun j => (f j).initial) sameFirst
    have red : v (g.reducer u.isBase).group u.reducerIndex=(f u).reducer := by
      unfold v values
      rw [ite_eq_right (cert.different u.isBase)]
      by_cases base : u.isBase=true
      · have eqn : (g.reducer u.isBase).group=g.base.group := by simp [Groups.reducer,base]
        rw [eqn,ite_eq_left rfl]
        exact congrArg (fun j => (f j).reducer) (base ▸ sameRed)
      · have scalar := Bool.eq_false_iff.mpr base
        have eqn : (g.reducer u.isBase).group=g.scalar.group := by simp [Groups.reducer,scalar]
        rw [eqn,ite_eq_right (Ne.symm cert.reducersApart),ite_eq_left rfl]
        exact congrArg (fun j => (f j).reducer) (scalar ▸ sameRed)
    apply (f u).physical cert.space cert.bounded cert.output (cert.reduceSpace _) (cert.reduceBound _)
    · intro two
      exact read g.hash u.first (by have := cert.count;omega) _ (first two) (f u).initialUnit
    · exact read g.hash _ (hi.trans_le cert.count) _ last (f u).finalUnit
    · exact read (g.reducer _) _ (ri.trans_le (cert.reduceCount _)) _ red (f u).reducerUnit
  · intro h member i hi a b c
    apply read ⟨h,member⟩ i hi (h.pinVal old i) _ original.2.2.1
    simp [v,values,a,b,c]

end Ironwood.R1CS.Circuit.JoinSplit.TransferPrf
