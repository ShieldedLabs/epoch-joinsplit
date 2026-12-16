import Proofs.Curve.Addition.Chord.SlopeWitness

namespace Ironwood.R1CS.Circuit.JoinSplit.FieldTrace
open PackedAdder Reduction PointFrame
open RecoveryJoinSplit (baseModulus)
open RecoveryJoinSplit.PointAddition (F)
set_option maxRecDepth 8192
local instance : NeZero baseModulus := ⟨by decide⟩

def Trace (b : ChipBody) (start pin gate : Nat) (w : Nat → Bool) (facts : (Nat → Bool) → Prop) :=
  ∃ v, Agree start w v ∧ ∀ z, Agree pin v z → PrefixHolds b z gate ∧ facts z

theorem takeSub {b : ChipBody} {start pin gate x y : Nat} {w : Nat → Bool} {I : (Nat → Bool) → Prop}
    (initial : Trace b start pin gate w I) (unit : w 0=true) (pos : 0<start) (order : start≤pin)
    (check : FieldSub.check b gate x y pin (pin+256) baseModulus) (xb : x+255≤pin) (yb : y+255≤pin)
    (a d : F) (args : ∀ z, I z → Reads z x a ∧ Reads z y d) :
    Trace b start (pin+511) (gate+511) w (fun z => I z ∧ Reads z (pin+256) (a-d)) := by
  obtain ⟨u,ku,old⟩ := initial
  obtain ⟨left,right⟩ := args u (old u (fun _ _ => rfl)).2
  obtain ⟨v,kv,accept⟩ := FieldSub.complete check (by decide) u ((ku 0 pos).symm.trans unit) xb yb
    a.val d.val left right (ZMod.val_lt _) (ZMod.val_lt _)
  refine ⟨v,agree_trans ku (agree_lower kv order),fun z ext => ?_⟩
  obtain ⟨gates,facts⟩ := old z (agree_trans kv (agree_lower ext (by omega)))
  obtain ⟨ret,more⟩ := accept z ext
  refine ⟨fun i hi => ?_,facts,ret.trans (subValue ..)⟩
  by_cases low : i<gate
  · exact gates i low
  · exact (show gate+(i-gate)=i by omega) ▸ more _ (by omega)

theorem takeField {b : ChipBody} {start pin gate : Nat} {w : Nat → Bool} {I : (Nat → Bool) → Prop}
    (initial : Trace b start pin gate w I) (order : start≤pin) (a : F) :
    Trace b start (pin+255) gate w (fun z => I z ∧ Reads z pin a) := by
  obtain ⟨u,ku,old⟩ := initial
  let v := install u pin a.val
  have kv : Agree pin u v := install_keep u pin a.val
  refine ⟨v,agree_trans ku (agree_lower kv order),fun z ext => ?_⟩
  obtain ⟨sat,facts⟩ := old z (agree_trans kv (agree_lower ext (by omega)))
  exact ⟨sat,facts,installField a ext⟩

theorem takeMux {b : ChipBody} {start pin gate count : Nat} {w : Nat → Bool} {I : (Nat → Bool) → Prop}
    (initial : Trace b start pin gate w I) (order : start≤pin) (ok : Forward.check b gate pin count) :
    Trace b start (pin+count) (gate+count) w I := by
  obtain ⟨u,ku,old⟩ := initial
  obtain ⟨v,kv,extra⟩ := Forward.complete ok u
  refine ⟨v,agree_trans ku (agree_lower kv order),fun z ext => ?_⟩
  obtain ⟨gates,facts⟩ := old z (agree_trans kv (agree_lower ext (by omega)))
  refine ⟨fun i hi => ?_,facts⟩
  by_cases low : i<gate
  · exact gates i low
  · exact (show gate+(i-gate)=i by omega) ▸ extra z ext _ (by omega)


theorem takeAdd {b : ChipBody} {start pin gate x y : Nat} {w : Nat → Bool} {I : (Nat → Bool) → Prop}
    (initial : Trace b start pin gate w I) (unit : w 0=true) (pos : 0<start) (order : start≤pin)
    (check : FieldAdd.check b gate x y pin (pin+256) (pin+513) baseModulus) (xb : x+255≤pin) (yb : y+255≤pin)
    (a d : F) (args : ∀ z, I z → Reads z x a ∧ Reads z y d) :
    Trace b start (pin+768) (gate+768) w (fun z => I z ∧ Reads z (pin+513) (a+d)) := by
  obtain ⟨u,ku,old⟩ := initial
  obtain ⟨left,right⟩ := args u (old u (fun _ _ => rfl)).2
  obtain ⟨v,kv,accept⟩ := FieldAdd.complete check (by decide) u ((ku 0 pos).symm.trans unit) xb yb
    a.val d.val left right (ZMod.val_lt _) (ZMod.val_lt _)
  refine ⟨v,agree_trans ku (agree_lower kv order),fun z ext => ?_⟩
  obtain ⟨gates,facts⟩ := old z (agree_trans kv (agree_lower ext (by omega)))
  obtain ⟨ret,more⟩ := accept z ext
  refine ⟨fun i hi => ?_,facts,ret⟩
  by_cases low : i<gate
  · exact gates i low
  · exact (show gate+(i-gate)=i by omega) ▸ more _ (by omega)

theorem Trace.map {b start pin gate w I J} (trace : Trace b start pin gate w I)
    (transform : ∀ z, PrefixHolds b z gate → I z → J z) : Trace b start pin gate w J := by
  obtain ⟨v,keep,done⟩ := trace
  refine ⟨v,keep,fun z ext => ?_⟩
  obtain ⟨holds,prior⟩ := done z ext
  exact ⟨holds,transform z holds prior⟩

private theorem wordMuxPrefix {b : ChipBody} {w : Nat → Bool} {e ctrl x y r}
    (holds : PrefixHolds b w (e+255)) (ok : wordMux b e ctrl x y r) :
    Canonical.value w r = if parity w ctrl then Canonical.value w y else Canonical.value w x := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have h := (gateAt_iff (List.all_eq_true.mp ok i (List.mem_range.mpr hi)) w).mp (holds (e+i) (by omega))
  simp only [parity_append,parity,Bool.xor_false] at h
  cases flag : parity w ctrl <;> simp [flag,Canonical.value,decode_bit _ _ hi,consecutive,parity] at h ⊢
  all_goals
    revert h
    cases w (x+i) <;> cases w (y+i) <;> cases w (r+i) <;> decide

theorem takeWordMux {b : ChipBody} {start pin gate x y ctrl} {w : Nat → Bool} {I : (Nat → Bool) → Prop}
    (initial : Trace b start pin gate w I) (order : start≤pin) (ok : wordMux b gate ctrl x y pin)
    (run : Forward.check b gate pin 255) (a d : F) (flag : Bool)
    (args : ∀ z, I z → Reads z x a ∧ Reads z y d ∧ parity z ctrl=flag) :
    Trace b start (pin+255) (gate+255) w (fun z => I z ∧ Reads z pin (if flag then d else a)) := by
  apply (takeMux initial order run).map
  intro z holds facts
  obtain ⟨lhs,rhs,selector⟩ := args z facts
  refine ⟨facts,?_⟩
  unfold Reads
  rw [wordMuxPrefix (e:=gate) (r:=pin) holds ok,selector]
  cases flag <;> assumption

theorem takeCanonical {b : ChipBody} {start pin gate x} {w : Nat → Bool} {I : (Nat → Bool) → Prop}
    (initial : Trace b start pin gate w I) (unit : w 0=true) (pos : 0<start) (order : start≤pin)
    (check : Canonical.check b gate x pin baseModulus) (before : x+255 ≤ pin)
    (a : F) (arg : ∀ z, I z → Reads z x a) : Trace b start (pin+256) (gate+257) w I := by
  obtain ⟨u,ku,old⟩ := initial
  obtain ⟨v,kv,accept⟩ := Canonical.complete check u ((ku 0 pos).symm.trans unit) before a.val
    (arg u (old u (fun _ _ => rfl)).2) a.isLt (by decide)
  refine ⟨v,agree_trans ku (agree_lower kv order),fun z ext => ?_⟩
  obtain ⟨prior,facts⟩ := old z (agree_trans kv (agree_lower ext (by omega)))
  refine ⟨fun i hi => ?_,facts⟩
  by_cases low : i<gate
  · exact prior i low
  · exact (show gate+(i-gate)=i by omega) ▸ accept z ext _ (by omega)

end Ironwood.R1CS.Circuit.JoinSplit.FieldTrace
