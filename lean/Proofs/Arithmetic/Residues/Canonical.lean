import Proofs.Arithmetic.Field.Canonical
import Proofs.Arithmetic.Reduction.WitnessTrace
import Circuit.PastaResidues

/-! The range predicate shared by the tuned product, squaring and fused
Poseidon frames. When bit 254 is set, the middle 128 bits must vanish and
an unsigned comparison checks the low 126 bits against p−2^254. -/
namespace Ironwood.R1CS.Circuit.JoinSplit.ResidueCanonical
open PackedAdder Reduction

def low := PastaResidues.pallas - 2^254

def lessForm (x fresh i : Nat) : List Nat :=
  if i = 0 then [0,x] else if low.testBit i then [0,fresh+i-1] else [fresh+i-1]

def comparison (body : ChipBody) (e x fresh j : Nat) : Bool :=
  let i := j+1
  let prev := lessForm x fresh j
  if low.testBit i then gateAt body (e+128+j) [x+i] (0::prev) [fresh+j]
  else gateAt body (e+128+j) [0,x+i] prev [fresh+j]

def check (body : ChipBody) (e x fresh : Nat) : Bool :=
  (List.range 128).all (fun j => gateAt body (e+j) [x+254] [x+126+j] []) &&
    (List.range 125).all (comparison body e x fresh) &&
    gateAt body (e+253) [x+254] (0::lessForm x fresh 125) []

def ltLow (x i : Nat) := decide (x%2^i < low%2^i)

private theorem evolve (x i : Nat) : ltLow x (i+1) =
    if low.testBit i then !(x.testBit i && !ltLow x i) else (!x.testBit i && ltLow x i) := by
  have a := Nat.mod_lt x (Nat.two_pow_pos i)
  have b := Nat.mod_lt low (Nat.two_pow_pos i)
  simp only [ltLow,Nat.mod_pow_succ (x := x) (b := 2) (k := i),Nat.mod_pow_succ (x := low) (b := 2) (k := i),
    ←Nat.toNat_testBit]
  cases low.testBit i <;> cases x.testBit i <;> simp <;> omega

private theorem vbit (w : Nat → Bool) (x : Nat) {i} (hi : i < 255) :
    (Canonical.value w x).toNat.testBit i = w (x+i) := by
  rw [BitVec.testBit_toNat]
  change (decode w (consecutive x) 255).getLsbD i = _
  rw [decode_bit _ _ hi]
  simp [consecutive,parity]

theorem compared {body : ChipBody} {e x fresh : Nat} {w : Nat → Bool} (ok : check body e x fresh)
    (sat : body.LocalHolds w) (one : w 0 = true) {i : Nat} (hi : i < 126) :
    parity w (lessForm x fresh i) = ltLow (Canonical.value w x).toNat (i+1) := by
  obtain ⟨⟨_,rows⟩,_⟩ := (Bool.and_eq_true_iff.mp ok).imp_left Bool.and_eq_true_iff.mp
  induction i with
  | zero =>
    rw [evolve,vbit w x (by decide : 0 < 255)]
    simp [ltLow,lessForm,parity,one,show low.testBit 0 = true by decide,Nat.mod_one]
  | succ i ih =>
    have last := ih (by omega)
    have gate := List.all_eq_true.mp rows i (List.mem_range.mpr (by omega))
    rw [evolve,vbit w x (show i+1 < 255 by omega),← last]
    by_cases top : low.testBit (i+1) <;>
      simp only [comparison,top,↓reduceIte] at gate <;>
      have h := gateAt_sound gate sat <;>
      simp only [lessForm,Nat.succ_ne_zero,↓reduceIte,top,parity,one,Bool.xor_false,Bool.true_xor,
        show fresh+(i+1)-1 = fresh+i by omega] at h ⊢ <;> simp_all [lessForm,parity]

private theorem middle {x : Nat} (zeros : ∀ i, 126 ≤ i → i < 254 → x.testBit i = false) :
    x%2^254 = x%2^126 := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_mod_two_pow,Nat.testBit_mod_two_pow]
  by_cases a : i < 126
  · simp [a,show i < 254 by omega]
  by_cases b : i < 254
  · simp [a,b,zeros i (by omega) b]
  · simp [a,b]

theorem sound {body : ChipBody} {e x fresh : Nat} {w : Nat → Bool} (ok : check body e x fresh)
    (sat : body.LocalHolds w) (one : w 0 = true) : (Canonical.value w x).toNat < PastaResidues.pallas := by
  let n := (Canonical.value w x).toNat
  have max : n < 2^255 := (Canonical.value w x).isLt
  obtain ⟨⟨upper,_⟩,final⟩ := (Bool.and_eq_true_iff.mp ok).imp_left Bool.and_eq_true_iff.mp
  have last := gateAt_sound final sat
  have cv := compared ok sat one (i := 125) (by decide)
  change parity w (lessForm x fresh 125) = ltLow n 126 at cv
  simp only [parity,one,Bool.xor_false,Bool.true_xor,cv] at last
  have pow : n = n%2^254 + 2^254*(n.testBit 254).toNat := by
    rw [←Nat.mod_eq_of_lt (a := n) max]
    simp only [Nat.testBit_mod_two_pow,show 254 < 255 by decide,decide_true,Bool.true_and]
    rw [show 255 = 254+1 by decide,Nat.mod_pow_succ,←Nat.toNat_testBit]
    simp
  change n < PastaResidues.pallas
  have threshold : PastaResidues.pallas = 2^254+low := by decide
  rw [threshold]
  by_cases hi : w (x+254)
  · have bit : n.testBit 254 := (vbit w x (by decide : 254 < 255)).trans hi
    have lowOK : n%2^126 < low := by
      have h : n%2^126 < low%2^126 := by simpa [hi,ltLow] using last
      rwa [Nat.mod_eq_of_lt (by decide : low < 2^126)] at h
    have mid := middle (x := n) fun i a b => by
      have row := gateAt_sound (List.all_eq_true.mp upper (i-126) (List.mem_range.mpr (by omega))) sat
      simpa [vbit w x (by omega : i < 255),parity,hi,show x+126+(i-126)=x+i by omega,n] using row
    rw [bit,mid] at pow
    simp only [Bool.toNat_true,Nat.mul_one] at pow
    omega
  · have bit : n.testBit 254 = false := by simpa [n,vbit w x (by decide : 254 < 255)] using hi
    rw [bit] at pow
    simp only [Bool.toNat_false,Nat.mul_zero,Nat.add_zero] at pow
    have := Nat.mod_lt n (Nat.two_pow_pos 254)
    omega

/-- Extend any canonical operand with the 125 comparator bits and validate
all 254 physical gates. Earlier pins are preserved, and later allocations
can change freely outside the allocated block. -/
theorem complete {body : ChipBody} {e x fresh : Nat} (ok : check body e x fresh)
    (w : Nat → Bool) (one : w 0 = true) (fits : x+255 ≤ fresh)
    (canonical : (Canonical.value w x).toNat < PastaResidues.pallas) :
    ∃ v, Agree fresh w v ∧ ∀ z, Agree (fresh+125) v z → ∀ j < 254, HoldsAt body z (e+j) := by
  let n := (Canonical.value w x).toNat
  let v := fun p => if p < fresh then w p else
    let i := p-fresh+1
    (low.testBit i ^^ ltLow n (i+1))
  have keep : Agree fresh w v := fun i hi => by simp [v,hi]
  refine ⟨v,keep,fun z ag => ?_⟩
  have old := agree_trans keep (agree_lower ag (by omega))
  have unit := (old 0 (by omega)).symm.trans one
  have input (i : Nat) (hi : i < 255) : z (x+i) = n.testBit i :=
    (old _ (by omega)).symm.trans (vbit w x hi).symm
  have raw (i : Nat) (hi : i < 125) : z (fresh+i) = (low.testBit (i+1) ^^ ltLow n (i+2)) := by
    rw [← ag _ (by omega)]
    simp [v,show ¬fresh+i < fresh by omega]
  have reg (i : Nat) (hi : i < 126) : parity z (lessForm x fresh i) = ltLow n (i+1) := by
    cases i with
    | zero =>
      rw [evolve,←input 0 (by decide)]
      simp [lessForm,ltLow,parity,unit,show low.testBit 0 = true by decide,Nat.mod_one]
    | succ i =>
      rw [lessForm,ite_eq_right (by omega),show fresh+(i+1)-1 = fresh+i by omega]
      cases bit : low.testBit (i+1) <;> simp [parity,unit,raw i (by omega),bit]
  have max : n < 2^255 := (Canonical.value w x).isLt
  have top (hi : n.testBit 254) : n = 2^254 + n%2^254 := by
    conv_lhs => rw [←Nat.mod_eq_of_lt (a := n) max]
    rw [show 255 = 254+1 by decide,Nat.mod_pow_succ,←Nat.toNat_testBit,hi]
    simp [Nat.add_comm]
  have lowBound (hi : n.testBit 254) : n%2^254 < low := by
    change n < PastaResidues.pallas at canonical
    have prime : PastaResidues.pallas = 2^254+low := by decide
    rw [prime] at canonical
    have := top hi
    omega
  obtain ⟨⟨upper,rows⟩,last⟩ := (Bool.and_eq_true_iff.mp ok).imp_left Bool.and_eq_true_iff.mp
  intro j hj
  by_cases before : j < 128
  · apply (gateAt_iff (List.all_eq_true.mp upper j (List.mem_range.mpr before)) z).mpr
    simp only [parity,Bool.xor_false,show x+126+j = x+(126+j) by omega,input 254 (by decide),input (126+j) (by omega)]
    by_cases hi : n.testBit 254
    · have bound := (lowBound hi).trans (by decide : low < 2^126)
      have b := Nat.testBit_lt_two_pow (bound.trans_le (Nat.pow_le_pow_right (by decide) (by omega : 126 ≤ 126+j)))
      simpa only [Nat.testBit_mod_two_pow,decide_eq_true (by omega : 126+j < 254),Bool.true_and,hi] using b
    · simp [hi]
  by_cases cmp : j < 253
  · let i := j-128
    have hi : i < 125 := by dsimp [i];omega
    have gate := List.all_eq_true.mp rows i (List.mem_range.mpr hi)
    rw [show e+j = e+128+i by dsimp [i];omega]
    have next := evolve n (i+1)
    cases bit : low.testBit (i+1) <;> simp only [comparison,bit,Bool.false_eq_true,↓reduceIte] at gate <;>
      apply (gateAt_iff gate z).mpr <;>
      simp only [parity,Bool.xor_false,unit,Bool.true_xor,input (i+1) (by omega),reg i (by omega),raw i hi,
        bit,Bool.false_xor,Bool.false_eq_true,↓reduceIte] at next ⊢ <;> rw [next]
    simp
  · rw [show j = 253 by omega]
    apply (gateAt_iff last z).mpr
    simp only [parity,Bool.xor_false,unit,Bool.true_xor,reg 125 (by decide),input 254 (by decide)]
    by_cases hi : n.testBit 254
    · have less := lowBound hi
      have b : n%2^126 = n%2^254 := by
        rw [←Nat.mod_eq_of_lt (a := n%2^254) (less.trans (by decide : low < 2^126))]
        simp
      simp only [hi,Bool.true_and,ltLow,Bool.not_eq_false',decide_eq_true_eq]
      rwa [Nat.mod_eq_of_lt (by decide : low < 2^126),b]
    · simp [hi]

end Ironwood.R1CS.Circuit.JoinSplit.ResidueCanonical
