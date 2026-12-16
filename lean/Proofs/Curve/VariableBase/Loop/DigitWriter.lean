import Proofs.Curve.VariableBase.DigitPorts
import Proofs.Arithmetic.Field.WitnessTrace

namespace Ironwood.R1CS.Circuit.JoinSplit.VariableBase.Digit
open PackedAdder PointSelectors PointFrame PositionalPorts PoseidonProof Reduction
open RecoveryJoinSplit (baseModulus)
local instance : NeZero baseModulus := ⟨by decide⟩
set_option maxRecDepth 8192

def schedule (b : ChipBody) := Forward.check b 0 6125 5355 && Forward.check b 5866 11991 255 &&
  (List.range (64*b.packets-6121)).all (fun j => gateAt b (6121+j) [] [] [])

private theorem layerRead {b : ChipBody} {w : Nat → Bool} (sat : PrefixHolds b w 5355)
    {gate pairs src dst ctrl} (checked : layer b gate pairs src dst ctrl) (lim : gate+765*pairs≤5355)
    {j k : Nat} (inside : j<pairs) (bit : k<765) :
    w (dst+765*j+k) = w (src+765*(2*j+(parity w ctrl).toNat)+k) := by
  have c := List.all_eq_true.mp (List.all_eq_true.mp checked j (List.mem_range.mpr inside)) k (List.mem_range.mpr bit)
  have h := (gateAt_iff c w).mp (sat _ (by omega))
  simp only [parity_append,parity,Bool.xor_false] at h
  cases eqn : parity w ctrl <;> rw [eqn] at h <;>
    simp only [Bool.toNat_false,Bool.toNat_true,Nat.add_zero] <;>
    revert h <;> generalize w (dst+765*j+k)=z <;> generalize w (src+765*(2*j)+k)=x <;>
    generalize w (src+765*(2*j+1)+k)=y <;> cases x <;> cases y <;> cases z <;> decide

private theorem picked {b : ChipBody} {w : Nat → Bool} (sat : PrefixHolds b w 5355) (checked : selector b)
    {k : Nat} (bit : k<765) : w (10715+k) = w (5+765*(index w).val+k) := by
  obtain ⟨⟨a,b⟩,c⟩ := (by simpa only [selector,Bool.and_eq_true] using checked)
  let t := fun xs => (parity w xs).toNat
  have lim (xs : List Nat) : t xs ≤ 1 := Bool.toNat_le _
  have r₃ := layerRead sat c (by decide) (j:=0) (by decide) bit
  have r₂ := layerRead sat b (by decide) (j:=t [0,1,2]) (by have := lim [0,1,2];omega) bit
  have r₁ := layerRead sat a (by decide) (j:=2*t [0,1,2]+t [0,2,4])
    (by have := lim [0,1,2]; have := lim [0,2,4];omega) bit
  simp only [Nat.mul_zero,Nat.zero_add,Nat.add_zero] at r₃
  exact r₃.trans (r₂.trans r₁)

private theorem sameIndex {w u : Nat → Bool} (h : Agree 6125 w u) : index u=index w := by
  simp only [index,parity,← h 0 (by decide),← h 1 (by decide),← h 2 (by decide),
    ← h 3 (by decide),← h 4 (by decide)]

/-- Extend the four signed control bits and all eight 765-bit table entries.
Only the selected y-coordinate needs to be canonical. -/
theorem complete {b : ChipBody} {out : Bus} (cert : check b out) (run : schedule b)
    (w : Nat → Bool) (unit : w 0=true) {y : F} (input : Reads w (5+765*(index w).val+255) y) :
    ∃ u, Agree 6125 w u ∧ b.LocalHolds u ∧ ∀ k : Fin 765,
      parity u (out[k.val]?.getD #[]).toList =
      if k.val<255 then w (5+765*(index w).val+k.val) else
        if k.val<510 then (if w 2 then y else -y).val.testBit (k.val-255)
        else w (5+765*(index w).val+k.val) := by
  have checks := cert
  simp only [check,Bool.and_eq_true,and_assoc] at checks
  obtain ⟨sel,neg,_⟩ := checks
  simp only [schedule,Bool.and_eq_true,and_assoc] at run
  obtain ⟨a,ka,first⟩ := Forward.complete run.1 w
  have gates : PrefixHolds b a 5355 := fun i hi => by simpa only [Nat.zero_add] using first a (fun _ _ => rfl) i hi
  have one := (ka 0 (by decide)).symm.trans unit
  have yi : Reads a 10970 y := readsOfBits fun i hi => by
    have read := picked gates sel (k:=255+i) (by omega)
    rw [sameIndex ka,←Nat.add_assoc,←Nat.add_assoc] at read
    exact read.trans ((ka _ (by have := (index w).isLt; omega)).symm.trans (readBit input hi))
  obtain ⟨v,kv,sub⟩ := FieldSub.completeWith (raw:=11480) neg (by decide) a one (by decide)
    (fun z keep => by rw [decodeLiteral ((keep 0 (by decide)).symm.trans one),decodeLiteral one])
    0 y.val (by rw [decodeLiteral one]; rfl) yi (by decide) (ZMod.val_lt _)
  obtain ⟨u,ku,last⟩ := Forward.complete run.2.1 v
  have early : Agree 11480 a u := agree_trans kv (agree_lower ku (by decide))
  have keep := agree_trans ka (agree_lower early (by decide))
  have sat : b.LocalHolds u := by
    intro e
    by_cases h : e.val<5355
    · simpa only [Nat.zero_add] using! first u early e.val h
    by_cases h' : e.val<5866
    · exact (show 5355+(e.val-5355)=e.val by omega) ▸ (sub u ku).2 (e.val-5355) (by omega)
    by_cases h'' : e.val<6121
    · exact (show 5866+(e.val-5866)=e.val by omega) ▸ last u (fun _ _ => rfl) (e.val-5866) (by omega)
    have pad := List.all_eq_true.mp run.2.2 (e.val-6121) (List.mem_range.mpr (by omega))
    rw [show 6121+(e.val-6121)=e.val by omega] at pad
    exact (gateAt_iff pad u).mpr rfl
  refine ⟨u,keep,sat,fun k => ?_⟩
  have cap := (index w).isLt
  have src : Reads u (5+765*(index u).val+255) y := by
    rw [sameIndex keep]
    exact readsOfBits fun i hi => (keep _ (by omega)).symm.trans (readBit input hi)
  rw [sound sat ((keep 0 (by decide)).symm.trans unit) cert src k,sameIndex keep,
    ← keep 2 (by decide),← keep (5+765*(index w).val+k.val) (by omega)]

end Ironwood.R1CS.Circuit.JoinSplit.VariableBase.Digit
