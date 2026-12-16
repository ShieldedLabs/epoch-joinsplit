import Proofs.Hash.Poseidon.Frames

/-! Construct all parent-frame values for an ordinary round. Returns of
multiplication, square and matrix calls receive the values computed by the
field program. Their callee witnesses can be attached independently. -/
namespace Ironwood.R1CS.Circuit.JoinSplit.PoseidonProof
open PackedAdder JoinSplit.Reduction
local instance : NeZero RecoveryJoinSplit.baseModulus := ⟨by decide⟩

private def putFields (w : Nat → Bool) (start : Nat) (values : Array F) := fun p =>
  if p < start then w p else (values[(p-start)/255]!).val.testBit ((p-start)%255)

private theorem installedField (w z : Nat → Bool) (start : Nat) (vs : Array F)
    (ag : Agree (start+255*vs.size) (putFields w start vs) z) (j : Nat) (hj : j < vs.size) :
    natAt z (start+255*j) = vs[j]!.val := by
  have eq : Canonical.value z (start+255*j) = BitVec.ofNat 255 vs[j]!.val := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    change (decode z (consecutive (start+255*j)) 255).getLsbD i = _
    rw [decode_bit _ _ hi,BitVec.getLsbD_ofNat,decide_eq_true hi,Bool.true_and]
    simp only [consecutive,parity,Bool.xor_false,←ag (start+255*j+i) (by omega),putFields,
      show ¬start+255*j+i < start by omega,↓reduceIte,
      show (start+255*j+i-start)/255=j by omega,show (start+255*j+i-start)%255=i by omega]
  unfold natAt
  rw [eq,BitVec.toNat_ofNat,Nat.mod_eq_of_lt ((ZMod.val_lt _).trans (by decide : RecoveryJoinSplit.baseModulus < 2^255))]

private theorem child_installed {s : Cursor} (w z : Nat → Bool) (vs : Array F) (o : Op)
    (external : o.gates = 0) (ag : Agree (s.next o).pin (putFields w s.pin (o.eval vs)) z) :
    Matches z (o.results s.pin) (o.eval vs) := by
  have fetch (j : Nat) (hj : j < (o.eval vs).size) : natAt z (s.pin+255*j) = (o.eval vs)[j]!.val := by
    apply installedField w z _ _ _ j hj
    cases o <;> simp_all [Op.gates,Cursor.next,Op.fresh,Op.arity,Op.eval]
  cases o <;> simp_all [Op.gates,Matches,Op.results,Op.eval]
  apply Array.ext (by simp)
  intro i hi _
  have small : i < 3 := hi
  obtain rfl|rfl|rfl : i=0 ∨ i=1 ∨ i=2 := by omega
  · simpa using fetch 0 (by decide)
  · simpa using fetch 1 (by decide)
  · simpa using fetch 2 (by decide)

private theorem pushMatches {w x y u v} (a : Matches w x u) (b : Matches w y v) :
    Matches w (x++y) (u++v) := by simpa only [Matches,Array.map_append] using congrArg₂ (· ++ ·) a b

def Prefix (d : ChipBody) (s : Cursor) (w : Nat → Bool) (vs : Array F) :=
  ∀ z, Agree s.pin w z → Matches z s.regs vs ∧ PrefixHolds d z s.gate

private theorem step {s : Cursor} {d : ChipDef} {w vs} (o : Op) (ok : s.checkOp d o)
    (unit : w 0 = true) (_pos : 0 < s.pin) (past : Prefix d.body s w vs) :
    ∃ v, Agree s.pin w v ∧ Prefix d.body (s.next o) v (vs++o.eval vs) := by
  by_cases ext : o.gates = 0
  · let v := putFields w s.pin (o.eval vs)
    have keep : Agree s.pin w v := fun i hi => by simp [v,putFields,hi]
    refine ⟨v,keep,fun z ag => ?_⟩
    obtain ⟨old,prev⟩ := past z (agree_trans keep (agree_lower ag (Nat.le_add_right ..)))
    exact ⟨pushMatches old (child_installed w z vs o ext ag),by simpa only [Cursor.next,ext,Nat.add_zero] using prev⟩
  cases o with
  | add i j =>
    obtain ⟨pars,add⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨hi,hj,xBound,yBound⟩ := of_decide_eq_true pars
    have now := (past w (fun _ _ => rfl)).1
    have av := now.get hi
    have bv := now.get hj
    obtain ⟨v,keep,holds⟩ := FieldAdd.complete add (by decide) w unit xBound yBound
      vs[i]!.val vs[j]!.val av bv (ZMod.val_lt _) (ZMod.val_lt _)
    refine ⟨v,keep,fun z ag => ?_⟩
    obtain ⟨old,prev⟩ := past z (agree_trans keep (agree_lower ag (Nat.le_add_right ..)))
    obtain ⟨result,gates⟩ := holds z ag
    refine ⟨pushMatches old ?_,?_⟩
    · simpa [Matches,Op.results,Op.eval,natAt,ZMod.val_add] using result
    · intro k hk
      by_cases prevGate : k < s.gate
      · exact prev _ prevGate
      have e : k = s.gate+(k-s.gate) := by omega
      change k < s.gate+768 at hk
      exact e ▸ gates (k-s.gate) (by omega)
  | _ => contradiction

theorem execute {d : ChipDef} (ops : List Op) (s : Cursor) (w : Nat → Bool) (vs : Array F)
    (ok : checkedOps d ops s) (one : w 0 = true) (pos : 0 < s.pin) (past : Prefix d.body s w vs) :
    ∃ z, Agree s.pin w z ∧ Prefix d.body (ops.foldl Cursor.next s) z (run ops vs) := by
  induction ops generalizing s w vs with
  | nil => exact ⟨w,fun _ _ => rfl,past⟩
  | cons o os ih =>
    obtain ⟨head,tail⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨v,keep,ext⟩ := step o head one pos past
    have grow : s.pin ≤ (s.next o).pin := Nat.le_add_right ..
    obtain ⟨z,next,rest⟩ := ih _ v _ tail ((keep 0 pos).symm.trans one) (by omega) ext
    exact ⟨z,agree_trans keep (agree_lower next grow),rest⟩

private theorem stableInputs {n w z} {vs : Array F}
    (old : Matches w (Cursor.begin n).regs vs) (ag : Agree (Cursor.begin n).pin w z) :
    Matches z (Cursor.begin n).regs vs := by
  rw [Matches,←old]
  apply Array.map_congr_left
  intro pin member
  obtain ⟨i,hi,rfl⟩ := Array.mem_map.mp member
  have h : i < n := Array.mem_range.mp hi
  unfold natAt
  apply congrArg BitVec.toNat
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  change (decode z (consecutive (1+255*i)) 255).getLsbD j = (decode w _ _).getLsbD j
  change Agree (1+255*n) w z at ag
  simp only [decode_bit _ _ hj,consecutive,parity,Bool.xor_false,ag _ (by omega : 1+255*i+j < 1+255*n)]

theorem programTrace_complete {chip : ChipDef} {p : Program} {w : Nat → Bool} {values : Array F}
    (ok : p.check chip) (one : w 0 = true) (inputs : Matches w (Cursor.begin p.inputs).regs values) :
    ∃ z, Agree (Cursor.begin p.inputs).pin w z ∧ chip.body.LocalHolds z ∧
      Matches z p.finish.regs (run p.ops values) := by
  simp only [Program.check,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨_,ops⟩,_,_,_,indices⟩,padding⟩,_⟩ := ok
  obtain ⟨z,keep,endOk⟩ := execute p.ops _ w values ops one (by simp [Cursor.begin])
    (fun u ag => ⟨stableInputs inputs ag,fun _ h => False.elim (Nat.not_lt_zero _ h)⟩)
  obtain ⟨represented,first⟩ := endOk z (fun _ _ => rfl)
  refine ⟨z,keep,?_,represented⟩
  intro i
  change HoldsAt chip.body z i.val
  by_cases active : i.val < p.finish.gate
  · exact first _ active
  · have ix : i.val-p.finish.gate < 64*chip.body.packets-p.finish.gate := by have := i.isLt;omega
    have h := List.all_eq_true.mp padding _ (List.mem_range.mpr ix)
    rw [show p.finish.gate+(i.val-p.finish.gate) = i.val by omega] at h
    exact (gateAt_iff h z).mpr rfl

theorem program_complete {chip : ChipDef} {p : Program} {w : Nat → Bool} {values : Array F}
    (ok : p.check chip) (one : w 0 = true) (inputs : Matches w (Cursor.begin p.inputs).regs values) :
    ∃ z, Agree (Cursor.begin p.inputs).pin w z ∧ chip.body.LocalHolds z ∧
      ∀ j : Fin 3, natAt z p.finish.regs[p.result j]! = (p.eval values j).val := by
  obtain ⟨z,keep,gates,regs⟩ := programTrace_complete ok one inputs
  simp only [Program.check,Bool.and_eq_true,decide_eq_true_eq] at ok
  exact ⟨z,keep,gates,fun j => regs.get (ok.1.1.2.2.2.2 j)⟩

/-- Fill the 255-bit prefix of a round from canonical field words, including
the state and all round constants. -/
def inputWords (values : Array F) := putFields (fun _ => true) 1 values

theorem inputWords_unit (values : Array F) : inputWords values 0=true := rfl

theorem inputWords_read (values : Array F) (i : Nat) (hi : i<values.size) :
    natAt (inputWords values) (1+255*i)=values[i]!.val :=
  installedField (fun _ => true) _ 1 values (fun _ _ => rfl) i hi

theorem inputWords_match (values : Array F) : Matches (inputWords values) (Cursor.begin values.size).regs values := by
  unfold Matches Cursor.begin
  apply Array.ext (by simp)
  intro i hi hj
  have bound : i<values.size := by simpa using hi
  simpa [bound] using inputWords_read values i bound

end Ironwood.R1CS.Circuit.JoinSplit.PoseidonProof
