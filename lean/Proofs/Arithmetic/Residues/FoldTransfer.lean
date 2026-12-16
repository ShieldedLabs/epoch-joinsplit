import Proofs.Arithmetic.Residues.Witness.Wide

namespace Ironwood.R1CS.Circuit.JoinSplit.ResidueFold
open PackedAdder Reduction ResidueCompress

def Segment (b : ChipBody) (w : Nat → Bool) (lo hi : Nat) := ∀ i, lo≤i → i<hi → HoldsAt b w i

structure LayerTransfer (b : ChipBody) (lo hi k : Nat) (xs : List BusWord) where
  cursor : Cursor
  words : List BusWord
  transfer : ∀ w : Nat → Bool, w 0=true → Segment b w lo hi →
    Nat.ModEq (2^k-1) (total k w xs) (total k w words)

/-- Each checked addition is justified by gates from the same constructed
interval, so no global circuit-satisfaction hypothesis is needed. -/
def certifyLayer (b : ChipBody) (lo hi k : Nat) (hk : 0<k) (st : Cursor) (xs : List BusWord) :
    Option (LayerTransfer b lo hi k xs) := do
  match hxs : xs with
  | x::y::z::rest =>
    let t := plan st.2 k x y z
    if gate : check t b st.1 st.2 k x y z then
      if valid : (List.range k).all (fun i =>
          lo≤st.1+t.offsets[i]?.getD 0 && st.1+t.offsets[i]?.getD 0+(atLane t st.2 x y z i).cost≤hi) then
        let next ← certifyLayer b lo hi k hk (st.1+t.cost,st.2+t.cost) rest
        return ⟨next.cursor,sum k x y z :: rotated t st.2 k x y z :: next.words,by
          intro w unit sat
          have localResult := soundOfLanes (t := t) (p := st.2) (x := x) (y := y) (z := z) hk unit (by
            intro i h
            have chk := List.all_eq_true.mp gate i (List.mem_range.mpr h)
            have bounds := List.all_eq_true.mp valid i (List.mem_range.mpr h)
            simp only [Bool.and_eq_true,decide_eq_true_eq] at bounds
            apply ((atLane t st.2 x y z i).holds_iff chk w).mp
            intro j hj
            exact sat _ (by omega) (by omega))
          simpa [hxs,total,Nat.add_assoc] using localResult.add (next.transfer w unit sat)⟩
      else none
    else none
  | [] | [_] | [_,_] => return ⟨st,_,fun _ _ _ => Nat.ModEq.rfl⟩
termination_by xs.length

private theorem terminalValue {b : ChipBody} {e r k lo hi : Nat} (hk : 0<k) (start : lo≤e) (finish : e+k≤hi)
    {x y : BusWord} (check : ResidueCarry.checked b e k false (bit x) (bit y) (consecutive r))
    (w : Nat → Bool) (one : w 0=true) (sat : Segment b w lo hi) :
    Nat.ModEq (2^k-1) (total k w [x,y]) (ResidueSplit.word w r k) := by
  obtain ⟨c,h⟩ := (ResidueCarry.packed_iff check hk w one).mp (fun i h => sat _ (by omega) (by omega))
  simp only [total,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero,ResidueCompress.read,ResidueSplit.word]
  simp only [ResidueCarry.flip,Bool.false_xor] at h
  cases c with
  | false => simpa [Nat.ModEq] using congrArg (· % (2^k-1)) h
  | true =>
    simp only [Bool.toNat_true,Nat.mul_one] at h
    have pos := Nat.two_pow_pos k
    rw [show (decode w (bit x) k).toNat + (decode w (bit y) k).toNat =
      (decode w (consecutive r) k).toNat + (2^k-1) by omega]
    exact (Nat.modEq_add_modulus_iff.mpr Nat.ModEq.rfl).symm

def FoldTransfer (b : ChipBody) (lo hi k r : Nat) (xs : List BusWord) :=
  ∀ w : Nat → Bool, w 0=true → Segment b w lo hi → Nat.ModEq (2^k-1) (total k w xs) (ResidueSplit.word w r k)

def certifyCascade (b : ChipBody) (lo hi k r : Nat) (hk : 0<k) :
    Nat → Cursor → (xs : List BusWord) → Option (PLift (FoldTransfer b lo hi k r xs))
  | 0,_,_ => none
  | fuel+1,st,xs => match xs with
    | [x,y] => do
      if limits : lo≤st.1 ∧ st.1+k≤hi then
        if check : ResidueCarry.checked b st.1 k false (bit x) (bit y) (consecutive r) then
          return ⟨terminalValue hk limits.1 limits.2 check⟩
        else none
      else none
    | rest => do
      let next ← certifyLayer b lo hi k hk st rest
      let valid ← certifyCascade b lo hi k r hk fuel next.cursor next.words
      return ⟨fun w unit sat => (next.transfer w unit sat).trans (valid.down w unit sat)⟩

def Site.Transfer (s : Site) (b : ChipBody) (hi : Nat) :=
  ∀ w : Nat → Bool, w 0=true → Segment b w s.gate hi →
    Nat.ModEq (2^s.k-1) (ResidueSplit.word w s.input s.bits) (ResidueSplit.word w s.result s.k)

def Site.certifyValue (s : Site) (b : ChipBody) (hi : Nat) : Option (PLift (s.Transfer b hi)) := do
  let n := (s.bits+s.k-1)/s.k
  if limits : 0<s.k ∧ s.bits≤s.k*n then
    let cs ← certifyCascade b s.gate hi s.k s.result limits.1 (n+1) (s.gate,s.result+s.k) (chunks s.input s.bits s.k n 0)
    return ⟨fun w unit sat => by
      have initial := chunksRead w s.input s.bits s.k n 0 (by simpa using limits.2)
      simpa using initial.symm.trans (cs.down w unit sat)⟩
  else none

/-- Construct the physical wide reduction, carry forward its numeric
congruence, and preserve all earlier bits for the caller. -/
theorem Site.complete {b : ChipBody} {s : Site} {t : Terminal}
    (checked : t.check b s.gate s.result s.k) (value : s.Transfer b (t.gate+s.k))
    (before : s.input+s.bits≤s.result) (w : Nat → Bool) (one : w 0=true) :
    ∃ v, Agree s.result w v ∧ ∀ z, Agree t.pin v z →
      Segment b z s.gate (t.gate+s.k) ∧
      Nat.ModEq (2^s.k-1) (ResidueSplit.word w s.input s.bits) (ResidueSplit.word z s.result s.k) := by
  obtain ⟨v,kv,good⟩ := t.complete checked w one
  refine ⟨v,kv,fun z ext => ?_⟩
  have bounds := checked
  simp only [Terminal.check,Bool.and_eq_true,and_assoc,decide_eq_true_eq] at bounds
  have old := agree_trans kv (agree_lower ext (by omega : s.result≤t.pin))
  have seg : Segment b z s.gate (t.gate+s.k) := fun i low high =>
    (show s.gate+(i-s.gate)=i by omega) ▸ good z ext _ (by omega)
  have unit := (old 0 bounds.1).symm.trans one
  have h := value z unit seg
  have same : ResidueSplit.word z s.input s.bits=ResidueSplit.word w s.input s.bits := by
    apply congrArg BitVec.toNat
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [decode_bit _ _ hi,consecutive,parity,Bool.xor_false,old _ (by omega : s.input+i<s.result)]
  exact ⟨seg,same ▸ h⟩

end Ironwood.R1CS.Circuit.JoinSplit.ResidueFold
