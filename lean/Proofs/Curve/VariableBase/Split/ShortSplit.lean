import Proofs.Curve.VariableBase.Split.Scalar
import Mathlib.Data.Fintype.Pigeonhole

namespace Ironwood.R1CS.Circuit.JoinSplit.VariableBase.FourSplit
open RecoveryJoinSplit.PallasGroup.ScalarSplit Integer BinaryWords PackedAdder
open RecoveryJoinSplit (scalarModulus)
open PoseidonProof (natAt)
set_option maxRecDepth 8192

abbrev Short (a : Int) := -(2^64) < a ∧ a < 2^64

private abbrev Limb := Fin (2^64)
private abbrev Box := (Limb × Limb) × (Limb × Limb)

private def linear (k : Nat) (x : Box) : Int :=
  coefficient x.1.1.val x.1.2.val - k * coefficient x.2.1.val x.2.2.val

private def residue (k : Nat) (x : Box) : Fin scalarModulus :=
  ⟨(linear k x % (scalarModulus:Int)).toNat, by
    have pos : (0:Int)<scalarModulus := by decide
    have := Int.emod_lt_of_pos (linear k x) pos
    omega⟩

/-- A short four-way decomposition always exists, independently of which
representative the witness generator chooses. Two distinct points of the
64-bit box agree modulo the scalar order. The norm bound rules out a zero
denominator for their difference. -/
theorem shortSplit (k : Nat) :
    ∃ a b c d : Int, Short a ∧ Short b ∧ Short c ∧ Short d ∧ ¬(c=0 ∧ d=0) ∧
      coefficient a b ≡ k * coefficient c d [ZMOD (scalarModulus:Int)] := by
  have card : Fintype.card (Fin scalarModulus) < Fintype.card Box := by
    simp only [Box,Limb,Fintype.card_prod,Fintype.card_fin]
    decide
  obtain ⟨x,y,distinct,hit⟩ := Fintype.exists_ne_map_eq_of_card_lt (residue k) card
  have pos : (0:Int)<scalarModulus := by decide
  have same : linear k x ≡ linear k y [ZMOD (scalarModulus:Int)] := by
    have h := congrArg (fun a : Fin scalarModulus => (a.val:Int)) hit
    simpa only [Int.ModEq,residue,Int.toNat_of_nonneg (Int.emod_nonneg _ pos.ne')] using h
  let sub := fun (u v : Limb) => (u.val:Int)-v.val
  have bound (u v : Limb) : Short (sub u v) := by unfold Short; dsimp [sub]; omega
  let a := sub x.1.1 y.1.1
  let b := sub x.1.2 y.1.2
  let c := sub x.2.1 y.2.1
  let d := sub x.2.2 y.2.2
  have relation : coefficient a b ≡ k * coefficient c d [ZMOD (scalarModulus:Int)] := by
    apply Int.modEq_iff_dvd.mpr
    apply (Int.modEq_iff_dvd.mp same).trans
    apply dvd_of_eq
    unfold linear coefficient
    dsimp [a,b,c,d,sub]
    ring
  have ha : Short a := bound _ _
  have hb : Short b := bound _ _
  refine ⟨a,b,c,d,ha,hb,bound _ _,bound _ _,?_,relation⟩
  rintro ⟨hc,hd⟩
  have ab : a=0 ∧ b=0 := by
    by_contra bad
    have nz := Split.ne_zero a b (by unfold Short at ha;omega) (by unfold Short at hb;omega) bad
    apply nz
    simpa only [Int.ModEq,coefficient,hc,hd,Int.zero_mul,Int.add_zero,Int.mul_zero,Int.zero_emod] using! relation
  dsimp [a,b,c,d,sub] at ab hc hd
  exact distinct (Prod.ext (Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega)))
    (Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))))

private theorem encode (x : Int) (h : Short x) :
    ∃ E : Nat, ∃ e : Bool, E < 2^65 ∧ 2*(E:Int)-(offset:Int)-e.toNat=x := by
  unfold Short at h
  unfold offset
  by_cases parity : (x+2^65)%2=0
  · exact ⟨((x+2^65)/2).toNat,true,by omega,by simp only [Bool.toNat_true];omega⟩
  · exact ⟨((x+2^65)/2).toNat,false,by omega,by simp only [Bool.toNat_false];omega⟩

private theorem putPart {x : Int} (h : Short x) (start : Nat) (w : Nat → Bool) :
    ∃ u, (∀ i<start, u i=w i) ∧ part u start=x := by
  obtain ⟨E,e,small,eq⟩ := encode x h
  let u := fun i => if i<start then w i else if i=start+65 then e else E.testBit (i-start)
  have same : digits u start 65=E := by
    rw [prefixValue]
    apply Nat.eq_of_testBit_eq
    intro i
    by_cases lo : i<65
    · rw [bit_value,pins_bit start 65 i lo]
      simp [parity,u,show i ≠ 65 by omega]
    · have large := Nat.pow_le_pow_right (by decide : 0<2) (Nat.le_of_not_gt lo)
      have range := value_lt u (pins start 65)
      rw [show (pins start 65).size=65 by simp [pins]] at range
      rw [Nat.testBit_lt_two_pow (range.trans_le large),Nat.testBit_lt_two_pow (small.trans_le large)]
  refine ⟨u,fun i hi => by simp [u,hi],?_⟩
  rw [part,same,show u (start+65)=e by simp [u]]
  exact eq

private theorem keepPart {u w : Nat → Bool} {j stop} (h : ∀ i<stop,u i=w i) (hj : j+65<stop) :
    part u j=part w j := by
  have eq : digits u j 65=digits w j 65 := by
    rw [prefixValue,prefixValue]
    apply Nat.eq_of_testBit_eq
    intro i
    by_cases lo : i<65
    · rw [bit_value,bit_value,pins_bit j 65 i lo]
      simp only [parity,h _ (show j+i<stop by omega)]
    · have bound (v : Nat → Bool) : value v (pins j 65)<2^i := by
        have range := value_lt v (pins j 65)
        rw [show (pins j 65).size=65 by simp [pins]] at range
        exact range.trans_le (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_gt lo))
      rw [Nat.testBit_lt_two_pow (bound u),Nat.testBit_lt_two_pow (bound w)]
  rw [part,part,eq,h _ hj]

/-- Preserve the scalar input and unit and fill exactly the four 66-bit
return intervals of jsSplit. The internal adder and reduction gates are
separate obligations. -/
theorem splitPins (w : Nat → Bool) :
    ∃ u, (∀ i<256,u i=w i) ∧ Scalar u := by
  obtain ⟨a,b,c,d,ha,hb,hc,hd,nz,eq⟩ := shortSplit (natAt w 1)
  obtain ⟨v,hv,va⟩ := putPart ha 256 w
  obtain ⟨r,hr,rb⟩ := putPart hb 322 v
  obtain ⟨s,hs,sc⟩ := putPart hc 388 r
  obtain ⟨u,hu,ud⟩ := putPart hd 454 s
  have keep (i) (hi : i<256) : u i=w i := by rw [hu _ (by omega),hs _ (by omega),hr _ (by omega),hv _ hi]
  have ua : part u 256=a := by rw [keepPart hu (by decide),keepPart hs (by decide),keepPart hr (by decide),va]
  have ub : part u 322=b := by rw [keepPart hu (by decide),keepPart hs (by decide),rb]
  have uc : part u 388=c := by rw [keepPart hu (by decide),sc]
  have input : natAt u 1=natAt w 1 := by
    unfold natAt Canonical.value
    apply congrArg BitVec.toNat
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [decode_bit _ _ hi,consecutive,parity,keep _ (show 1+i<256 by omega)]
  exact ⟨u,keep,⟨by rw [ua,ub,uc,ud,input]; exact eq,by rw [uc,ud]; exact nz⟩⟩

end Ironwood.R1CS.Circuit.JoinSplit.VariableBase.FourSplit
