import Proofs.Arithmetic.Residues.TerminalPrefix

namespace Ironwood.R1CS.Circuit.JoinSplit.ResidueIdentity
open PackedAdder Reduction ResidueCompress PastaResidues

def AccumulatorTerminal.negaCheck (s : AccumulatorTerminal) (b : ChipBody) (k e pin : Nat) (goal : Poly) :=
  (0<k && s.target+2≤2^k) && s.prefixCheck b (2^k+1) k e pin goal &&
  ResidueCarry.checked b s.trace.gate k true s.left s.right (literal (s.target+1))

private theorem negaTotal {x y : BitVec k} {t : Nat} (small : t+2≤2^k)
    (eqn : Nat.ModEq (2^k+1) t (x.toNat+y.toNat)) :
    ResidueCarry.Total true x y (BitVec.ofNat k (t+1)) := by
  have hx := x.isLt
  have hy := y.isLt
  let m := 2^k+1
  have low : t<m := by dsimp [m];omega
  have val : (x.toNat+y.toNat)%m=t := (show (x.toNat+y.toNat)%m=t%m from eqn.symm).trans (Nat.mod_eq_of_lt low)
  have target : (BitVec.ofNat k (t+1)).toNat=t+1 := by simp [Nat.mod_eq_of_lt (by omega : t+1<2^k)]
  unfold ResidueCarry.Total
  rw [target]
  by_cases first : x.toNat+y.toNat<m
  · rw [Nat.mod_eq_of_lt first] at val
    exact ⟨true,by simp [ResidueCarry.flip,val]⟩
  · have sub : x.toNat+y.toNat-m<m := by dsimp [m] at *;omega
    rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt sub] at val
    exact ⟨false,by simp [ResidueCarry.flip];dsimp [m] at *;omega⟩

/-- The modular identity implies the exact checked terminal carry constraints. -/
theorem AccumulatorTerminal.completeNega {b : ChipBody} {s : AccumulatorTerminal} {k e pin goal}
    (ok : s.negaCheck b k e pin goal) (w : Nat → Bool) (one : w 0=true)
    (input : ∀ z, Agree pin w z → ((2^k+1 : Nat) : Int) ∣ eval z goal) :
    ∃ v, Agree pin w v ∧ ∀ z, Agree s.trace.pin v z → ∀ i<s.trace.gate+k-e, HoldsAt b z (e+i) := by
  simp only [AccumulatorTerminal.negaCheck,Bool.and_eq_true,and_assoc,decide_eq_true_eq] at ok
  obtain ⟨hk,range,firstGates,carry⟩ := ok
  obtain ⟨pos,beforeGate,atPin⟩ := AccumulatorTerminal.prefixBounds firstGates
  obtain ⟨v,keep,prior⟩ := s.prefixComplete firstGates w one input
  refine ⟨v,keep,fun z ext i hi => ?_⟩
  have old := agree_trans keep (agree_lower ext (by omega))
  have unit := (old 0 pos).symm.trans one
  obtain ⟨lanes,bound⟩ := prior z ext
  by_cases early : i<s.trace.gate-e
  · exact lanes i early
  have total := negaTotal range bound
  rw [←decodeLiteral unit (s.target+1) k] at total
  rw [show e+i=s.trace.gate+(e+i-s.trace.gate) by omega]
  exact (ResidueCarry.packed_iff carry hk z unit).mpr total _ (by omega)

def negaSplitTerms (p r k : Nat) := rawTerms 1 p (2*k) ++ rawTerms (-1) r (k+1)

def negaSplitConstruction (b : ChipBody) (e p r k : Nat) :
    Option {s : AccumulatorTerminal // s.negaCheck b k e (r+k+1) (negaSplitTerms p r k)} := do
  let acc := ((Acc.new k .nega).word (rawBus p (2*k)) 0).word (rawBus r (k+1)) 0 true
  let s ← compressTerminal 128 acc ⟨e,r+k+1,#[]⟩
  if ok : s.negaCheck b k e (r+k+1) (negaSplitTerms p r k) then return ⟨s,ok⟩ else none

theorem preserveWord {w z : Nat → Bool} {pin p k : Nat} (ext : Agree pin w z) (le : p+k≤pin) :
    ResidueSplit.word z p k=ResidueSplit.word w p k := by
  apply congrArg BitVec.toNat
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [decode_bit _ _ hi,consecutive,parity,Bool.xor_false,ext _ (by omega : p+i<pin)]

/-- A two-limb input extends to its actual canonical residue modulo 2^k+1
and all satisfying packed gates of the negacyclic split. -/
theorem completeNegaSplit {b : ChipBody} {s : AccumulatorTerminal} {k e p r}
    (ok : s.negaCheck b k e (r+k+1) (negaSplitTerms p r k)) (hk : 0<k) (before : p+2*k≤r)
    (w : Nat → Bool) (one : w 0=true) :
    ∃ v, Agree r w v ∧ ∀ z, Agree s.trace.pin v z →
      ResidueSplit.word z r (k+1)=ResidueSplit.word w p (2*k)%(2^k+1) ∧
      ∀ i<s.trace.gate+k-e, HoldsAt b z (e+i) := by
  let n := ResidueSplit.word w p (2*k)
  let m := 2^k+1
  let u := install w r (n%m)
  have ku : Agree r w u := install_keep w r (n%m)
  have fit : n%m<2^(k+1) := by
    have rem := Nat.mod_lt n (show 0<m from Nat.succ_pos _)
    have powPos : 0 < 2^k := Nat.two_pow_pos k
    change n % m < 2^k+1 at rem
    rw [Nat.pow_succ]
    change n % m < 2^k*2
    omega
  have residue (z : Nat → Bool) (ext : Agree (r+k+1) u z) : ResidueSplit.word z r (k+1)=n%m := by
    have h : Agree (r+(k+1)) u z := by simpa [Nat.add_assoc] using ext
    change (decode z (consecutive r) (k+1)).toNat=_
    rw [installed h,BitVec.toNat_ofNat,Nat.mod_eq_of_lt fit]
  have valid (z : Nat → Bool) (ext : Agree (r+k+1) u z) :
      ((2^k+1 : Nat) : Int) ∣ eval z (negaSplitTerms p r k) := by
    have old := agree_trans ku (agree_lower ext (by omega))
    rw [negaSplitTerms,append,rawTerms_eval,rawTerms_eval,one_mul,neg_one_mul,residue z ext,preserveWord old before]
    have eqn : Nat.ModEq m (n%m) n := Nat.mod_modEq ..
    simpa only [sub_eq_add_neg] using Nat.modEq_iff_dvd.mp eqn
  obtain ⟨v,kv,accept⟩ := s.completeNega ok u ((ku 0 (by omega)).symm.trans one) valid
  have bound : r+k+1≤s.trace.pin := by
    have limits := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).1).2
    have bounds := AccumulatorTerminal.prefixBounds limits
    omega
  refine ⟨v,agree_trans ku (agree_lower kv (by omega)),fun z ext =>
    ⟨residue z (agree_trans kv (agree_lower ext bound)),accept z ext⟩⟩

end Ironwood.R1CS.Circuit.JoinSplit.ResidueIdentity
