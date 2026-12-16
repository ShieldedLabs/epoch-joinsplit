import Proofs.Arithmetic.Residues.FoldTransfer
import Proofs.Arithmetic.Residues.Witness.Leaf

namespace Ironwood.R1CS.Circuit.JoinSplit.ResidueIdentity
open PackedAdder Reduction ResidueFold

structure TreeWriter (b : ChipBody) (x : Span) (j : Nat) (t : Tree) where
  wide : ResidueFold.Terminal
  neg : AccumulatorTerminal
  shape : 0<j ∧ x.pin+x.bits≤t.wide.result ∧ t.wide.input=x.pin ∧ t.wide.bits=x.bits ∧ t.wide.k=2*j ∧
    t.cyclic.input=t.wide.result ∧ t.cyclic.width=j ∧ t.cyclic.e=wide.gate+2*j ∧
    t.cyclic.result=wide.pin ∧ t.wide.result+2*j≤t.cyclic.result
  wideChecked : wide.check b t.wide.gate t.wide.result t.wide.k
  transfer : t.wide.Transfer b (wide.gate+t.wide.k)
  cyclic : ResidueSplit.check b t.cyclic.e t.wide.result t.cyclic.result j
  negative : neg.negaCheck b j (t.cyclic.e+j) (t.cyclic.result+j+(j+1)) (negaSplitTerms t.wide.result (t.cyclic.result+j) j)

def Tree.writer (t : Tree) (b : ChipBody) (x : Span) (j : Nat) : Option (TreeWriter b x j t) := do
  let ⟨wide,ok⟩ ← t.wide.construction b
  let value ← t.wide.certifyValue b (wide.gate+t.wide.k)
  let c := t.cyclic
  if shape : 0<j ∧ x.pin+x.bits≤t.wide.result ∧ t.wide.input=x.pin ∧ t.wide.bits=x.bits ∧ t.wide.k=2*j ∧
      c.input=t.wide.result ∧ c.width=j ∧ c.e=wide.gate+2*j ∧ c.result=wide.pin ∧ t.wide.result+2*j≤c.result then
    if ck : ResidueSplit.check b c.e t.wide.result c.result j then
      let ⟨neg,good⟩ ← negaSplitConstruction b (c.e+j) t.wide.result (c.result+j) j
      return ⟨wide,neg,shape,ok,value.down,ck,by simpa only [Nat.add_assoc] using good⟩
    else none
  else none

/-- One input word extends to both returned signed residues in the packed
tree. All three contiguous pieces satisfy their gates on the same witness. -/
theorem TreeWriter.complete {b : ChipBody} {x : Span} {j : Nat} {t : Tree} (s : TreeWriter b x j t)
    (w : Nat → Bool) (one : w 0=true) :
    ∃ v, Agree t.wide.result w v ∧ ∀ z, Agree s.neg.trace.pin v z →
      Segment b z t.wide.gate (s.neg.trace.gate+j) ∧
      ∀ sign : Bool, Nat.ModEq (pairModulus j sign) (x.read w) ((t.span sign).read z) := by
  obtain ⟨hj,before,inp,bits,k,src,width,gate,pin,space⟩ := s.shape
  have beforeWide : t.wide.input+t.wide.bits≤t.wide.result := by simpa only [inp,bits] using before
  obtain ⟨u,ku,wide⟩ := t.wide.complete s.wideChecked s.transfer beforeWide w one
  have positive : 0<t.wide.result := by
    have bo := s.wideChecked
    simp only [ResidueFold.Terminal.check,Bool.and_eq_true,and_assoc,decide_eq_true_eq] at bo
    exact bo.1
  have unitU := (ku 0 positive).symm.trans one
  obtain ⟨c,kc,mask⟩ := ResidueSplit.complete s.cyclic hj space u unitU
  have unitC := (kc 0 (by omega)).symm.trans unitU
  have negOk : s.neg.negaCheck b j (t.cyclic.e+j) ((t.cyclic.result+j)+j+1)
      (negaSplitTerms t.wide.result (t.cyclic.result+j) j) := by simpa only [Nat.add_assoc] using s.negative
  obtain ⟨v,kv,negative⟩ := completeNegaSplit negOk hj (by omega) c unitC
  have bounds := AccumulatorTerminal.prefixBounds (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp negOk).1).2
  refine ⟨v,agree_trans ku (agree_trans (agree_lower kc (by omega)) (agree_lower kv (by omega))),fun z ext => ?_⟩
  have zc := agree_trans kv (agree_lower ext (by omega : t.cyclic.result+j ≤ s.neg.trace.pin))
  have zu := agree_trans kc (agree_lower zc (by omega : t.cyclic.result≤t.cyclic.result+j))
  obtain ⟨g0,m0⟩ := wide z (pin ▸ zu)
  obtain ⟨m2,g2⟩ := negative z ext
  have g1 := mask z zc
  have m1 := ResidueSplit.soundOfSegment s.cyclic hj ((zu 0 (by omega)).symm.trans unitU) g1
  have yz := preserveWord zc (by omega : t.wide.result+2*j≤t.cyclic.result+j)
  rw [←yz] at m2
  rw [k,inp,bits,pairFactor] at m0
  refine ⟨?_,fun sign => ?_⟩
  · intro n lo hi
    by_cases first : n<t.cyclic.e
    · exact g0 n lo (by omega)
    by_cases second : n<t.cyclic.e+j
    · exact (show t.cyclic.e+(n-t.cyclic.e)=n by omega) ▸ g1 _ (by omega)
    exact (show t.cyclic.e+j+(n-(t.cyclic.e+j))=n by omega) ▸ g2 _ (by omega)
  · cases sign with
    | false =>
      simpa only [Tree.span,Bool.false_eq_true,↓reduceIte,width,Span.read,pairModulus] using
        (m0.of_dvd (dvd_mul_right _ _)).trans (show Nat.ModEq (2^j-1) _ _ from m1.symm)
    | true =>
      have zmod : Nat.ModEq (2^j+1) (ResidueSplit.word z t.wide.result (2*j))
          (ResidueSplit.word z (t.cyclic.result+j) (j+1)) := by
        rw [m2]; exact (Nat.mod_modEq ..).symm
      simpa only [Tree.span,↓reduceIte,width,Span.read,pairModulus] using
        (m0.of_dvd (dvd_mul_left _ _)).trans zmod

end Ironwood.R1CS.Circuit.JoinSplit.ResidueIdentity
