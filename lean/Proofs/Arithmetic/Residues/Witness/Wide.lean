import Proofs.Arithmetic.Residues.Wide
import Proofs.Arithmetic.Binary.ForwardGates

/-! Construct the packed compressor scratch before filling the reserved
Mersenne residue. The terminal end-around sum determines which representation
of zero is usable, including the all-ones value. -/
namespace Ironwood.R1CS.Circuit.JoinSplit.ResidueFold
open PackedAdder Reduction ResidueCompress

structure Terminal where
  gate : Nat
  pin : Nat
  left : BusWord
  right : BusWord

/-- Recover the actual two affine input words of the end-around adder. -/
def terminalPlan (body : ChipBody) (k : Nat) : Nat → Cursor → List BusWord → Option Terminal
  | 0, _, _ => none
  | fuel+1, st, xs => match xs with
    | [x,y] => some ⟨st.1,st.2,x,y⟩
    | _ => do
      let (next,ys) ← layer body k st xs
      terminalPlan body k fuel next ys

private def outside (r k endPin p : Nat) := decide (p<r ∨ r+k≤p ∧ p<endPin)
private def physicalForm (b : ChipBody) (s : Side) (e : Nat) := ((b.csr s).pins e).toList

private def independentGate (b : ChipBody) (r k endPin e : Nat) :=
  let a := physicalForm b .a e
  let d := physicalForm b .b e
  let c := physicalForm b .c e
  (a++d++c).all (outside r k endPin) && gateAt b e a d c

/-- Checks that the earlier compressor gates and the terminal operands use
only inputs or constructed scratch, and that the terminal adder writes the
reserved word. -/
def Terminal.check (t : Terminal) (b : ChipBody) (e r k : Nat) :=
  decide (0<r ∧ 0<k ∧ e≤t.gate ∧ t.pin=r+k+(t.gate-e)) &&
  Forward.check b e (r+k) (t.gate-e) &&
  (List.range (t.gate-e)).all (fun i => independentGate b r k t.pin (e+i)) &&
  (List.range k).all (fun i => (bit t.left i ++ bit t.right i).all (outside r k t.pin)) &&
  ResidueCarry.checked b t.gate k false (bit t.left) (bit t.right) (consecutive r)

def Site.construction (s : Site) (b : ChipBody) : Option {t : Terminal // t.check b s.gate s.result s.k} := do
  let n := (s.bits+s.k-1)/s.k
  let t ← terminalPlan b s.k (n+1) (s.gate,s.result+s.k) (chunks s.input s.bits s.k n 0)
  if ok : t.check b s.gate s.result s.k then return ⟨t,ok⟩ else none

private theorem parity_outside {r k endPin : Nat} {w z : Nat → Bool}
    (h : ∀ p, outside r k endPin p → w p=z p) {f : List Nat}
    (ok : f.all (outside r k endPin)) : parity w f=parity z f := by
  induction f with
  | nil => rfl
  | cons a f ih =>
    obtain ⟨head,tail⟩ := Bool.and_eq_true_iff.mp ok
    simp only [parity,h a head,ih tail]

private theorem word_outside {r k endPin : Nat} {w z : Nat → Bool}
    (h : ∀ p, outside r k endPin p → w p=z p) (x : BusWord)
    (ok : ∀ i<k, (bit x i).all (outside r k endPin)) : decode w (bit x) k=decode z (bit x) k := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [decode_bit _ _ hi,decode_bit _ _ hi,parity_outside h (ok i hi)]

private theorem gate_outside {r k endPin e : Nat} {b : ChipBody} {w z : Nat → Bool}
    (h : ∀ p, outside r k endPin p → w p=z p) (ok : independentGate b r k endPin e)
    (sat : HoldsAt b w e) : HoldsAt b z e := by
  simp only [independentGate,List.all_append,Bool.and_eq_true] at ok
  apply (gateAt_iff ok.2 z).mpr
  rw [←parity_outside h ok.1.1.1,←parity_outside h ok.1.1.2,←parity_outside h ok.1.2]
  exact (gateAt_iff ok.2 w).mp sat

/-- Every input prefix extends to satisfying witness values for the full
balanced compressor tree and its terminal cyclic adder. Future allocations
leave all these equations true. -/
theorem Terminal.complete {b : ChipBody} {t : Terminal} {e r k : Nat}
    (ok : t.check b e r k) (w : Nat → Bool) (one : w 0=true) :
    ∃ v, Agree r w v ∧ ∀ z, Agree t.pin v z → ∀ i < t.gate+k-e, HoldsAt b z (e+i) := by
  simp only [Terminal.check,Bool.and_eq_true,and_assoc,decide_eq_true_eq] at ok
  obtain ⟨pos,hk,le,pin,forward,avoids,reads,term⟩ := ok
  obtain ⟨u,ku,cs⟩ := Forward.complete forward w
  let x := decode u (bit t.left) k
  let y := decode u (bit t.right) k
  let sum := x.toNat+y.toNat
  let m := 2^k-1
  let value := if sum≤m then sum else sum-m
  let v := fun i => if i<r+k then install u r value i else u i
  have xv := x.isLt
  have yv := y.isLt
  have small : value<2^k := by dsimp [value,sum,m];split <;> omega
  have ku' : Agree r w v := by
    intro i hi
    simp only [v,show i<r+k by omega,↓reduceIte,install,hi]
    exact ku i (by omega)
  refine ⟨v,ku',fun z az i hi => ?_⟩
  have keep : ∀ j, outside r k t.pin j → u j=z j := by
    intro j hj
    rcases of_decide_eq_true hj with low|high
    · rw [←az j (by omega)]
      simp [v,install,low,show j<r+k by omega]
    · rw [←az j high.2]
      simp [v,show ¬j<r+k by omega]
  by_cases earlier : i<t.gate-e
  · apply gate_outside (e := e+i) keep (List.all_eq_true.mp avoids i (List.mem_range.mpr earlier))
    exact cs u (fun _ _ => rfl) i earlier
  have same (j : Nat) (hj : j<k) := List.all_eq_true.mp reads j (List.mem_range.mpr hj)
  have hx := word_outside keep t.left (fun j hj => (show _ ∧ _ by simpa only [List.all_append,Bool.and_eq_true] using same j hj).1)
  have hy := word_outside keep t.right (fun j hj => (show _ ∧ _ by simpa only [List.all_append,Bool.and_eq_true] using same j hj).2)
  have word : (decode z (consecutive r) k).toNat=value := by
    have ext : Agree (r+k) (install u r value) z := by
      intro j hj
      rw [←az j (by omega)]
      simp [v,hj]
    rw [installed ext,BitVec.toNat_ofNat,Nat.mod_eq_of_lt small]
  have unit := ((ku' 0 pos).trans (az 0 (by omega))).symm.trans one
  have total : ResidueCarry.Total false (decode z (bit t.left) k) (decode z (bit t.right) k)
      (decode z (consecutive r) k) := by
    rw [←hx,←hy]
    change ∃ c : Bool, sum+c.toNat=_+2^k*(ResidueCarry.flip false c).toNat
    rw [word]
    by_cases lo : sum≤m
    · exact ⟨false,by simp [value,lo,ResidueCarry.flip]⟩
    · exact ⟨true,by simp [value,lo,ResidueCarry.flip,m];dsimp [m] at lo;omega⟩
  rw [show e+i=t.gate+(e+i-t.gate) by omega]
  exact (ResidueCarry.packed_iff term hk z unit).mpr total _ (by omega)

end Ironwood.R1CS.Circuit.JoinSplit.ResidueFold
