import Proofs.Compiler.Support
import Proofs.Compiler.LocalConstraints

namespace Ironwood.R1CS.CompiledWitness

abbrev Values := ChipGroup → Nat → Nat → Bool

def endWord (g : ChipGroup) := g.wordBase+g.invocations*g.body.wordStride

/-- Verify the compiler's private word ranges after the public prefix. -/
def checkWords (limit cursor : Nat) : List ChipGroup → Bool
  | [] => decide (cursor≤limit)
  | g::rest => decide (cursor≤g.wordBase ∧ g.body.usedWords≤g.body.wordStride) &&
    checkWords limit (endWord g) rest

theorem cursorBound {gs : List ChipGroup} {n b} (ok : checkWords n b gs) : b≤n := by
  induction gs generalizing b with
  | nil => exact of_decide_eq_true ok
  | cons g gs ih =>
    obtain ⟨h,t⟩ := Bool.and_eq_true_iff.mp ok
    have := (of_decide_eq_true h).1
    have limit := ih t
    dsimp [endWord] at limit
    omega

theorem bounds {gs : List ChipGroup} {n b} (ok : checkWords n b gs) {g : ChipGroup} (mem : g ∈ gs) :
    b≤g.wordBase ∧ endWord g≤n ∧ g.body.usedWords≤g.body.wordStride := by
  induction gs generalizing b with
  | nil => simp at mem
  | cons a gs ih =>
    obtain ⟨h,t⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨lo,cap⟩ := of_decide_eq_true h
    rcases List.mem_cons.mp mem with rfl|later
    · exact ⟨lo,cursorBound t,cap⟩
    · obtain ⟨x,y,z⟩ := ih t later
      exact ⟨Nat.le_trans lo (Nat.le_trans (Nat.le_add_right ..) x),y,z⟩

/-- The frame invocation and local word that own a compiled witness word. -/
def locate (word : Nat) : List ChipGroup → Option (ChipGroup × Nat × Nat)
  | [] => none
  | g::rest =>
    if g.wordBase≤word ∧ word<endWord g then
      let rel := word-g.wordBase
      some (g,rel/g.body.wordStride,rel%g.body.wordStride)
    else locate word rest

private theorem locateRange {gs : List ChipGroup} {n b word} (ok : checkWords n b gs) {g : ChipGroup}
    (mem : g∈gs) (lo : g.wordBase≤word) (hi : word<endWord g) :
    locate word gs=some (g,(word-g.wordBase)/g.body.wordStride,(word-g.wordBase)%g.body.wordStride) := by
  induction gs generalizing b with
  | nil => simp at mem
  | cons a gs ih =>
    obtain ⟨_,t⟩ := Bool.and_eq_true_iff.mp ok
    rcases List.mem_cons.mp mem with rfl|later
    · simp [locate,lo,hi]
    · have after := Nat.le_trans (bounds t later).1 lo
      simp [locate,show ¬word<endWord a by omega,ih t later]

theorem locateWord {gs : List ChipGroup} {n b} (ok : checkWords n b gs) {g : ChipGroup}
    (mem : g∈gs) {i off : Nat} (active : i<g.invocations) (small : off<g.body.wordStride) :
    locate (g.wordBase+i*g.body.wordStride+off) gs=some (g,i,off) := by
  let stride := g.body.wordStride
  have positive : 0<stride := Nat.two_pow_pos _
  have next := Nat.mul_le_mul_right stride active
  have bound : g.wordBase+i*stride+off<endWord g := by
    change (i+1)*stride≤g.invocations*stride at next
    rw [Nat.add_mul,Nat.one_mul] at next
    change g.wordBase+i*stride+off<g.wordBase+g.invocations*stride
    change off<stride at small
    omega
  rw [locateRange ok mem (by omega) bound]
  have rel : g.wordBase+i*stride+off-g.wordBase=off+stride*i := by rw [Nat.mul_comm stride i];omega
  change some (g,(g.wordBase+i*stride+off-g.wordBase)/stride,(g.wordBase+i*stride+off-g.wordBase)%stride)=_
  rw [rel,Nat.add_mul_div_left _ _ positive,Nat.div_eq_of_lt small,Nat.zero_add,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt small]

/-- Interpret a physical bit reference directly on the public statement or
the local frame pins. Alignment gaps carry zero. -/
def read (C : ChipCircuit) (pub : Witness C.publicWords) (v : Values) (r : BitRef) : Bool :=
  if r.word<C.numWords ∧ r.bit<64 then
    if h : r.word<C.publicWords then (pub ⟨r.word,h⟩).getLsbD r.bit else
      match locate r.word C.groups.toList with
      | none => false
      | some (g,i,off) => off<g.body.usedWords && v g i (1+64*off+r.bit)
  else false

def assemble (C : ChipCircuit) (pub : Witness C.publicWords) (v : Values) : Witness C.numWords :=
  fun word =>
    if h : word.val<C.publicWords then pub ⟨word.val,h⟩ else
      match locate word.val C.groups.toList with
      | none => 0
      | some (g,i,off) => if off<g.body.usedWords then pack64 fun k => v g i (1+64*off+k.val) else 0

theorem bit {C pub v} (r : BitRef) : (assemble C pub v).bit r.word r.bit=read C pub v r := by
  by_cases hw : r.word<C.numWords
  · by_cases hb : r.bit<64
    · simp only [Witness.bit,assemble,read,hw,hb,and_self,↓reduceIte]
      by_cases hp : r.word<C.publicWords
      · simp [hp]
      · simp only [hp,↓reduceDIte]
        cases lookup : locate r.word C.groups.toList with
        | none => simp
        | some data =>
          rcases data with ⟨g,i,off⟩
          by_cases valid : off<g.body.usedWords
          · simp only [valid,↓reduceIte,decide_true,Bool.true_and]
            exact getLsbD_pack64 _ ⟨r.bit,hb⟩
          · simp [valid]
    · simp [Witness.bit,hw,BitVec.getLsbD_of_ge _ _ (Nat.le_of_not_gt hb),read,hb]
  · simp [Witness.bit,hw,read]

theorem publicHolds {C : ChipCircuit} (pub : Witness C.publicWords) (v : Values) (pos : 0<C.publicWords)
    (fits : C.publicWords≤C.numWords) (unit : pub.bit 0 0=true) :
    C.toInstance.PublicHolds pub (assemble C pub v) := by
  change 0<C.publicWords ∧ C.publicWords≤C.numWords ∧ (assemble C pub v).bit 0 0=true ∧
    ∀ i : Fin C.publicWords, (if h : i.val<C.numWords then assemble C pub v ⟨i.val,h⟩ else 0#64)=pub i
  refine ⟨pos,fits,?_,?_⟩
  · have h := bit (C:=C) (pub:=pub) (v:=v) ⟨0,0⟩
    simp only [read,Nat.lt_of_lt_of_le pos fits,show 0<64 by decide,and_self,↓reduceIte,pos] at h
    exact h.trans (by simpa [Witness.bit,pos] using unit)
  · intro i
    have hw := Nat.lt_of_lt_of_le i.isLt fits
    change (if h : i.val<C.numWords then assemble C pub v ⟨i.val,h⟩ else 0#64)=pub i
    rw [dite_eq_left hw]
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    have eqn := bit (C:=C) (pub:=pub) (v:=v) ⟨i.val,j⟩
    have hp : i.val<C.publicWords := i.isLt
    simpa [read,Witness.bit,hw,hp,hj] using eqn

theorem pin {C : ChipCircuit} (ok : checkWords C.numWords C.publicWords C.groups.toList)
    {pub : Witness C.publicWords} {v : Values} (unit : pub.bit 0 0=true) (pos : 0<C.publicWords)
    {g : ChipGroup} (mem : g∈C.groups.toList) {i p : Nat} (active : i<g.invocations) (bound : p≤64*g.body.usedWords)
    (frameUnit : v g i 0=true) : g.pinVal (assemble C pub v) i p=v g i p := by
  change (assemble C pub v).bit (g.pinRef i p).word (g.pinRef i p).bit=_
  rw [bit]
  obtain ⟨lo,hi,cap⟩ := bounds ok mem
  cases p with
  | zero =>
    have global := publicHolds pub v pos (cursorBound ok) unit
    change read C pub v ⟨0,0⟩=_
    exact ((bit (C:=C) (pub:=pub) (v:=v) ⟨0,0⟩).symm.trans global.2.2.1).trans frameUnit.symm
  | succ p =>
    let off := p/64
    let addr := g.wordBase+i*g.body.wordStride+off
    have small : off<g.body.usedWords := by dsimp [off];omega
    have before := Nat.mul_le_mul_right g.body.wordStride active
    change (i+1)*g.body.wordStride≤g.invocations*g.body.wordStride at before
    rw [Nat.add_mul,Nat.one_mul] at before
    have limit : addr<C.numWords := by dsimp [addr];unfold endWord at hi;omega
    have privateWord : ¬addr<C.publicWords := by dsimp [addr];omega
    change read C pub v ⟨addr,p%64⟩=v g i (p+1)
    have address : locate addr C.groups.toList=some (g,i,off) := locateWord ok mem active (Nat.lt_of_lt_of_le small cap)
    unfold read
    rw [ite_eq_left (show addr<C.numWords ∧ p%64<64 from ⟨limit,Nat.mod_lt _ (by decide)⟩),
      dite_eq_right privateWord,address]
    simp only [small,decide_true,Bool.true_and]
    change v g i (1+64*off+p%64)=v g i (p+1)
    exact congrArg (v g i) (by dsimp [off];omega)

end Ironwood.R1CS.CompiledWitness
