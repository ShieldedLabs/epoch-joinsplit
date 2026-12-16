import Proofs.Hash.Blake2b.Compression

/-! Honest construction for the packed BLAKE2b compression. At each half-G,
extend the existing pin assignment by three words and prove the new gates
remain satisfied under any further extension. -/
namespace Ironwood.R1CS.Circuit.RecoveryBlake2
open PackedAdder

abbrev Pins := Nat → Bool
def Agree (p : Nat) (u v : Pins) := ∀ i < p, u i = v i
def Stable (p : Nat) (f : Pins → α) := ∀ u v, Agree p u v → f u = f v
def Block (b : ChipBody) (u : Pins) (start len : Nat) := ∀ k < len, HoldsAt b u (start+k)

private theorem restrict {p q : Nat} {u v : Pins} (h : Agree q u v) (le : p ≤ q) :
    Agree p u v := fun i hi => h i (by omega)
private theorem joinAgree {p : Nat} {u v z : Pins} (h : Agree p u v) (g : Agree p v z) :
    Agree p u z := fun i hi => (h i hi).trans (g i hi)

private theorem readPins {w : Pins} {p : Nat} {x : Word}
    (bits : ∀ i < 64, w (p+i) = x.getLsbD i) : word w (consecutive p) = x := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simpa [word,decode_bit _ _ hi,consecutive,parity] using bits i hi

private theorem stablePins {p x : Nat} (h : x+64 ≤ p) : Stable p (fun w => word w (consecutive x)) := by
  intro u v agree
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simpa [word,decode_bit _ _ hi,consecutive,parity] using agree (x+i) (by omega)

private theorem stableHalf {p : Nat} {q : Four PinWord} {rd rb : Nat}
    (h : Stable p (fun w => readFour w q)) (hd : rd < 64) (hb : rb < 64) :
    Stable (p+192) (fun w => readFour w (halfPins q p rd rb)) := by
  intro u v agree
  have old := h u v (restrict agree (by omega))
  have d := congrArg Four.d old
  have b := congrArg Four.b old
  simp only [readFour] at d b
  simp only [halfPins,readFour,readXor,readRot _ _ _ hd,readRot _ _ _ hb,
    stablePins (x := p+64) (by omega) u v agree,stablePins (x := p+128) (by omega) u v agree,d,b]

private def write (w : Pins) (p : Nat) (a d b : Word) : Pins := fun i =>
  if i < p then w i else if i < p+64 then a.getLsbD (i-p) else
    if i < p+128 then d.getLsbD (i-(p+64)) else b.getLsbD (i-(p+128))

private theorem assigned (u w : Pins) (p : Nat) (a d b : Word)
    (h : Agree (p+192) (write w p a d b) u) :
    word u (consecutive p) = a ∧ word u (consecutive (p+64)) = d ∧
      word u (consecutive (p+128)) = b := by
  refine ⟨readPins ?_,readPins ?_,readPins ?_⟩ <;> intro i hi <;> rw [← h _ (by omega)] <;>
    simp [write,show ¬p+i < p by omega,show p+i < p+64 by omega,
      show ¬p+64+i < p by omega,show ¬p+64+i < p+64 by omega,show p+64+i < p+128 by omega,
      show ¬p+128+i < p by omega,show ¬p+128+i < p+64 by omega,show ¬p+128+i < p+128 by omega]

private theorem blockAppend {b : ChipBody} {u : Pins} {e m n : Nat}
    (a : Block b u e m) (c : Block b u (e+m) n) : Block b u e (m+n) := by
  intro k hk
  by_cases h : k < m
  · exact a k h
  · have := c (k-m) (by omega)
    rwa [show e+m+(k-m) = e+k by omega] at this

theorem extendHalf {body : ChipBody} {e p rd rb : Nat} {q : Four PinWord} {m : PinWord}
    (w : Pins) (unit : w 0 = true) (pos : 0 < p)
    (sq : Stable p (fun w => readFour w q)) (sm : Stable p (fun w => word w m))
    (hd : rd < 64) (check : checkHalf body e p rd rb q m) :
    ∃ v, Agree p w v ∧ ∀ u, Agree (p+192) v u → Block body u e 192 := by
  obtain ⟨a,d,b,h1,h2,h3,_⟩ := half_complete (readFour w q) (word w m) rd rb
  let v := write w p a d b
  have keep : Agree p w v := fun i hi => by simp [v,write,hi]
  refine ⟨v,keep,?_⟩
  intro u after
  have same := joinAgree keep (restrict after (by omega))
  have one : u 0 = true := (same 0 pos).symm.trans unit
  have old : readFour w q = readFour u q := sq w u same
  have msg : word w m = word u m := sm w u same
  obtain ⟨pa,pd,pb⟩ := assigned u w p a d b after
  obtain ⟨⟨checkA,checkD⟩,checkB⟩ := (Bool.and_eq_true_iff.mp check).imp_left Bool.and_eq_true_iff.mp
  rw [old] at h1 h2 h3
  rw [msg] at h2
  have ha := (JoinSplit.addEquations_iff (by decide) ..).mp h1
  have hD := (JoinSplit.addEquations_iff (by decide) ..).mp h2
  have hB := (JoinSplit.addEquations_iff (by decide) ..).mp h3
  simp only [readFour] at ha hD hB
  have ca := checkAdder_complete checkA one (show word u (consecutive p) = _ by rwa [pa])
  have cd := checkAdder_complete checkD one (show word u (halfPins q p rd rb).a = word u (consecutive p) + word u m by
    simp only [halfPins,readXor,pd,pa,hD])
  have cb := checkAdder_complete checkB one (show word u (halfPins q p rd rb).c = word u q.c + word u (halfPins q p rd rb).d by
    simp only [halfPins,readRot _ _ _ hd,readXor,pd,pb,hB])
  exact blockAppend (m := 128) (n := 64) (blockAppend (m := 64) (n := 64) ca cd) cb

private theorem selectedStable {st : Array PinWord} {p : Nat} (hs : st.size = 16) (j : Nat)
    (stable : Stable p (fun w => words w st)) : Stable p (fun w => readFour w (select st j)) := by
  intro u v agree
  change readFour u (select st j) = readFour v (select st j)
  rw [readSelect _ _ _ hs,readSelect _ _ _ hs]
  exact congrArg (fun s => select s j) (stable u v agree)

private theorem stableNext {st : Array PinWord} {e : Nat} (op : Operation)
    (hs : st.size = 16) (stable : Stable (1665+e) (fun w => words w st)) :
    Stable (1665+e+384) (fun w => words w (next st op e)) := by
  let p := 1665+e
  have mid := stableHalf (selectedStable hs op.mixIndex stable) (by decide : 32 < 64) (by decide : 24 < 64)
  have final := stableHalf mid (by decide : 16 < 64) (by decide : 63 < 64)
  intro u v agree
  unfold next
  simp only [readPut]
  rw [show words u st = words v st from stable _ _ (restrict agree (by omega))]
  exact congrArg (put (words v st) op.mixIndex) (final u v (restrict agree (by omega)))

theorem extendG {body : ChipBody} {st : Array PinWord} {e : Nat} (op : Operation)
    (w : Pins) (unit : w 0 = true) (hs : st.size = 16) (stable : Stable (1665+e) (fun w => words w st))
    (left : op.leftMessage < 16) (right : op.rightMessage < 16) (check : checkG body st op e) :
    ∃ v, Agree (1665+e) w v ∧ ∀ u, Agree (1665+e+384) v u → Block body u e 384 := by
  obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp check
  let p := 1665+e
  have sq := selectedStable hs op.mixIndex stable
  have sm (j bound : Nat) (h : j < 16) (lo : 1665 ≤ bound) :
      Stable bound (fun u => word u (input (8+j))) := stablePins (by omega)
  obtain ⟨v,pres,low⟩ := extendHalf w unit (by omega) sq (sm _ _ left (by omega))
    (by decide) a
  have one : v 0 = true := (pres 0 (by omega)).symm.trans unit
  have mid := stableHalf sq (by decide : 32 < 64) (by decide : 24 < 64)
  obtain ⟨z,keep,high⟩ := extendHalf v one (by omega) mid (sm _ _ right (by omega))
    (by decide) b
  refine ⟨z,joinAgree pres (restrict keep (by omega)),?_⟩
  intro u later
  exact blockAppend (m := 192) (n := 192) (low u (joinAgree keep (restrict later (by omega))))
    (high u (restrict later (by omega)))

theorem extendTrace {body : ChipBody} (ops : List Operation) (st : Array PinWord) (e : Nat)
    (w : Pins) (unit : w 0 = true) (hs : st.size = 16) (stable : Stable (1665+e) (fun w => words w st))
    (bounds : ops.all (fun op => op.leftMessage < 16 && op.rightMessage < 16))
    (check : (replay body ops st e).2) :
    ∃ v, Agree (1665+e) w v ∧
      Stable (1665+e+ops.length*384) (fun u => words u (replay body ops st e).1) ∧
      ∀ u, Agree (1665+e+ops.length*384) v u → Block body u e (ops.length*384) := by
  induction ops generalizing st e w with
  | nil =>
    exact ⟨w,fun _ _=>rfl,stable,by intro u h i hi; simp at hi⟩
  | cons op ops ih =>
    obtain ⟨localOK,others⟩ := Bool.and_eq_true_iff.mp check
    obtain ⟨fields,more⟩ := Bool.and_eq_true_iff.mp bounds
    obtain ⟨l,r⟩ := Bool.and_eq_true_iff.mp fields
    obtain ⟨v,keep,head⟩ := extendG op w unit hs stable (of_decide_eq_true l) (of_decide_eq_true r) localOK
    have one : v 0 = true := (keep 0 (by omega)).symm.trans unit
    have nextSt := stableNext op hs stable
    have addr : 1665+(e+384) = 1665+e+384 := by omega
    rw [← addr] at nextSt
    obtain ⟨z,keepTail,stableTail,tail⟩ := ih _ _ v one ((nextSize ..).trans hs) nextSt more others
    have total : 1665+e+(op::ops).length*384 = 1665+(e+384)+ops.length*384 := by simp; omega
    refine ⟨z,joinAgree keep (restrict keepTail (by omega)),?_,?_⟩
    · simp only [replay,total]
      exact stableTail
    intro u later
    rw [total] at later
    have prefixOK := head u (joinAgree (restrict keepTail (by omega)) (restrict later (by omega)))
    have both := blockAppend prefixOK (tail u later)
    simpa only [List.length_cons,Nat.add_mul,Nat.one_mul,Nat.add_comm 384] using both

private theorem parityAgree (xs : List Nat) (u v : Pins)
    (h : ∀ i ∈ xs, u i = v i) : parity u xs = parity v xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [parity,h x (by simp),ih (fun i hi => h i (by simp [hi]))]

private theorem initialBound : ∀ i : Fin 16, ∀ k : Fin 64,
    (initial[i.val]! k.val).all (· < 1665) := by decide +kernel

private theorem initialStable : Stable 1665 (fun w => words w initial) := by
  intro u v agree
  apply Array.ext (by simp [words])
  intro i hi _
  have ix : i < 16 := by simpa [words,initial_size] using hi
  simp only [words,Array.getElem_map]
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  simp only [word,decode_bit _ _ hk]
  apply parityAgree
  intro pin member
  have cert := initialBound ⟨i,ix⟩ ⟨k,hk⟩
  have pos : i < initial.size := initial_size ▸ ix
  rw [getElem!_pos initial i pos] at cert
  exact agree pin (of_decide_eq_true (List.all_eq_true.mp cert _ member))

private theorem stableCV (u v : Pins) (ag : Agree 1665 u v) : cv u = cv v := by
  apply Vector.ext
  intro i hi
  simp only [cv,Vector.getElem_ofFn]
  exact stablePins (x := 1+64*i) (by omega) u v ag

/-- Coverage of padded equations beyond the 36,864 adders' bit gates and
160 digest materialization gates. The general soundness theorem needs only a
subset; honest assignment existence requires every active matrix equation. -/
def padding (body : ChipBody) : Bool :=
  (List.range (64*body.packets-37024)).all fun j => gateAt body (37024+j) [] [] []

private theorem count : schedule.length = 96 := by decide
private theorem bounds : schedule.all (fun op => op.leftMessage < 16 && op.rightMessage < 16) := by decide

attribute [local irreducible] digestBus replay schedule initial

set_option maxRecDepth 8192 in
/-- Every initial assignment of the 1,664 input bits extends to an actual
satisfying assignment of the complete checked BLAKE2b compression frame.
This includes the materialized output prefix and every padded matrix equation. -/
theorem complete {chip : ChipDef} (checked : check chip) (pad : padding chip.body)
    (w : Pins) (one : w 0 = true) : ∃ z, Agree 1665 w z ∧ chip.body.LocalHolds z := by
  obtain ⟨rounds,outputs⟩ := Bool.and_eq_true_iff.mp checked
  obtain ⟨v,keep,stable,holds⟩ := extendTrace (body := chip.body) schedule initial 0 w one
    initial_size initialStable bounds rounds
  rw [count] at stable holds
  let st := (replay chip.body schedule initial 0).1
  change Stable 38529 (fun u => words u st) at stable
  change ∀ u, Agree 38529 v u → Block chip.body u 0 36864 at holds
  have size : st.size = 16 := (replay_size ..).trans initial_size
  let z : Pins := fun i => if i < 38529 then v i else parity v (digestBus st (i-38529))
  have pres : Agree 38529 v z := fun i hi => by simp [z,hi]
  have total : Agree 1665 w z := joinAgree keep (restrict pres (by decide))
  have oneZ := (total 0 (by decide)).symm.trans one
  have dig (k : Fin 512) : parity v (digestBus st k.val) = parity z (digestBus st k.val) := by
    rw [digestBit v st size,digestBit z st size,stableCV v z (restrict pres (by decide))]
    have same : words v st = words z st := stable _ _ pres
    rw [same]
  refine ⟨z,total,?_⟩
  intro j
  change HoldsAt chip.body z j.val
  by_cases inside : j.val < 36864
  · simpa using holds z pres j.val inside
  by_cases digestGate : j.val < 37024
  · let k : Fin 512 := ⟨j.val-36864,by omega⟩
    have short : k.val < 160 := by dsimp [k]; omega
    have h := List.all_eq_true.mp outputs k (List.mem_finRange k)
    simp only [checkOutput,short,↓reduceIte,Bool.and_eq_true] at h
    have loc : j.val = 36864+k.val := by dsimp [k]; omega
    rw [loc]
    apply (gateAt_iff h.2 z).mpr
    have bit : z (38529+k.val) = parity z (digestBus st k.val) := by
      change (if 38529+k.val < 38529 then _ else _) = _
      rw [ite_eq_right (by omega),Nat.add_sub_cancel_left]
      exact dig k
    change (parity z [0] && parity z ((38529+k.val)::digestBus st k.val)) = false
    simp [parity,oneZ,bit]
  · have jbound := j.isLt
    have ix : j.val-37024 < 64*chip.body.packets-37024 := by omega
    have h := List.all_eq_true.mp pad (j.val-37024) (List.mem_range.mpr ix)
    rw [show 37024+(j.val-37024) = j.val by omega] at h
    exact (gateAt_iff h z).mpr rfl

end Ironwood.R1CS.Circuit.RecoveryBlake2
