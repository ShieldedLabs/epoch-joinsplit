import Proofs.Hash.Blake3.Soundness

namespace HashBased.BLAKE3.Pins

/-- Only pins with positive numbers below the next allocation point are live. -/
def Agree (base : Nat) (u w : Nat → Bool) : Prop := ∀ p, p < base → u p = w p

def Stable (base : Nat) (v : Bus) : Prop :=
  ∀ u w, Agree base u w → word u v = word w v
def BanksStable (base : Nat) (s : Banks) : Prop := ∀ j, Stable base (s.get j)

private theorem Agree.weaken {u w : Nat → Bool} {a b : Nat} (h : Agree b u w)
    (ha : a ≤ b) : Agree a u w := fun p hp => h p (by omega)

theorem stable_pins {base ptr : Nat} (h : ptr+32 ≤ base) : Stable base (pins ptr) := by
  intro u w agree
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [word_bit _ _ i hi, pins, Vector.getElem_ofFn, eval, Bool.xor_false]
  rw [agree (ptr+i) (by omega)]

private theorem stable_xor {base : Nat} {x y : Bus} (hx : Stable base x) (hy : Stable base y) :
    Stable base (xorBus x y) := by
  intro u w ha
  simp only [word_xor, hx u w ha, hy u w ha]

private theorem stable_rotate {base : Nat} {x : Bus} (hx : Stable base x) (k : Nat) :
    Stable base (rotate x k) := by
  intro u w ha
  simp only [word_rotate, hx u w ha]

private theorem stable_weaken {base hi : Nat} {x : Bus} (h : Stable base x) (hh : base ≤ hi) :
    Stable hi x := fun u w ha => h u w (ha.weaken hh)

private theorem stable_next {base : Nat} {s msgBank : Banks} (hs : BanksStable base s) (op : HalfStep) :
    BanksStable (base+95) (emitHalf s op base msgBank).banks := by
  rcases op with ⟨⟨a,b,c,d⟩,m,rd,rb⟩
  intro j
  have gf (f : Fin 16 → Bus) : (Vector.ofFn f).get j = f j := Vector.getElem_ofFn ..
  change Stable (base+95) ((Vector.ofFn (fun i : Fin 16 =>
    if i = a then xorBus (pins (base + 31)) (s.get d) else
    if i = b then rotate (pins (base + 63)) rb else
    if i = c then xorBus (pins (base + 63)) (s.get b) else
    if i = d then rotate (pins (base + 31)) rd else s.get i)).get j)
  rw [gf]
  split
  · exact stable_xor (stable_pins (by omega)) (stable_weaken (hs d) (by omega))
  split
  · exact stable_rotate (stable_pins (by omega)) _
  split
  · exact stable_xor (stable_pins (by omega)) (stable_weaken (hs b) (by omega))
  split
  · exact stable_rotate (stable_pins (by omega)) _
  · exact stable_weaken (hs j) (by omega)

private def write (w : Nat → Bool) (base : Nat) (mid md mb : Word) : Nat → Bool := fun p =>
  if p < base then w p
  else if p < base+31 then mid.getLsbD (p+1-base)
  else if p < base+63 then md.getLsbD (p-(base+31))
  else if p < base+95 then mb.getLsbD (p-(base+63))
  else w p

private theorem read_pins {u : Nat → Bool} {ptr : Nat} {v : Word} (hp : 0 < ptr)
    (h : ∀ i, i < 32 → u (ptr+i) = v.getLsbD i) : word u (pins ptr) = v := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [word_bit _ _ _ hi]
  simp only [pins, Vector.getElem_ofFn, eval, Bool.xor_false]
  simp only [show ptr+i ≠ 0 by omega, ite_false]
  exact h i hi

private def midBus (x y : Bus) (base : Nat) : Bus := Vector.ofFn fun i =>
  if i.val = 0 then add x[0] y[0] else [base+i.val-1]

private theorem read_mid {u : Nat → Bool} {base : Nat} {x y : Bus} (hb : 0 < base)
    {v : Word} (h0 : v = word u x + word u y)
    (h : ∀ i, 0 < i → i < 32 → u (base+i-1) = v.getLsbD i) :
    word u (midBus x y base) = v := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [word_bit _ _ _ hi]
  by_cases iz : i = 0
  · subst i
    simp only [midBus, Vector.getElem_ofFn, ite_true, eval_add, h0, BitVec.getLsbD_add (by decide : 0 < 32),
      BitVec.carry_zero, Bool.xor_false, word_bit u _ 0 (by decide)]
  · simp only [midBus, Vector.getElem_ofFn, iz, ite_false, eval, Bool.xor_false,
      show base+i-1 ≠ 0 by omega]
    exact h i (by omega) hi

private theorem xor_cancel (x y : Word) : (x ^^^ y) ^^^ x = y := by
  apply BitVec.eq_of_getLsbD_eq
  intro i _
  simp only [BitVec.getLsbD_xor]
  exact (by decide : ∀ a b : Bool, ((a ^^ b) ^^ a) = b) _ _

private theorem write_half (w : Nat → Bool) (s msgBank : Banks) (op : HalfStep) (base : Nat)
    (hb : 0 < base) (hs : BanksStable base s) (hm : BanksStable base msgBank) :
    ∃ v, Agree base w v ∧ ∀ u, Agree (base+95) v u →
        ∀ e ∈ (emitHalf s op base msgBank).equations, e.Holds u := by
  rcases op with ⟨⟨a,b,c,d⟩,m,rd,rb⟩
  let msg := msgBank.get (Fin.ofNat 16 m.toNat)
  let mid := word w (s.get a) + word w (s.get b)
  let md := word w (s.get d) ^^^ (mid + word w msg)
  let mb := word w (s.get b) ^^^ (word w (s.get c) + md.rotateRight rd)
  let v := write w base mid md mb
  have old : Agree base w v := by intro p hp; simp [v,write,hp]
  refine ⟨v,old,?_⟩
  intro u agree
  have prior : Agree base w u := fun p hp => (old p hp).trans (agree p (by omega))
  have read (j : Fin 16) : word u (s.get j) = word w (s.get j) := (hs j w u prior).symm
  have readMsg : word u msg = word w msg := (hm _ w u prior).symm
  have sumMid : word u (midBus (s.get a) (s.get b) base) = mid := by
    apply read_mid hb (by simp [mid,read])
    intro i h1 h2
    rw [← agree _ (by omega)]
    simp [v,write,show ¬base+i-1 < base by omega,show base+i-1 < base+31 by omega,
      show base+i-1+1-base = i by omega]
  have readD : word u (pins (base+31)) = md := by
    apply read_pins (by omega)
    intro i hi
    rw [← agree _ (by omega)]
    simp [v,write,show ¬base+31+i < base by omega, show ¬base+31+i < base+31 by omega,
      show base+31+i < base+63 by omega]
  have readB : word u (pins (base+63)) = mb := by
    apply read_pins (by omega)
    intro i hi
    rw [← agree _ (by omega)]
    simp [v,write,show ¬base+63+i < base by omega, show ¬base+63+i < base+31 by omega,
      show ¬base+63+i < base+63 by omega,show base+63+i < base+95 by omega]
  let mixedD := pins (base+31)
  let mixedB := pins (base+63)
  let midPins := midBus (s.get a) (s.get b) base
  change ∀ e ∈ (addRows (s.get a) (s.get b) midPins ++
    addRows midPins msg (xorBus mixedD (s.get d)) ++
    addRows (s.get c) (rotate mixedD rd) (xorBus mixedB (s.get b))), e.Holds u
  intro e he
  rcases List.mem_append.mp he with h | h
  · rcases List.mem_append.mp h with h | h
    · exact (rows_iff ..).mpr (by simp [midPins,sumMid,read,mid]) e h
    · apply (rows_iff ..).mpr _ e h
      simp [midPins,mixedD,word_xor,readD,read,readMsg,sumMid,md,xor_cancel]
  · apply (rows_iff ..).mpr _ e h
    simp [mixedD,mixedB,word_xor,word_rotate,readB,readD,read,mb,xor_cancel]


/-- Starting from arbitrary input pins, extend the assignment through each
half-G while preserving all existing pins. -/
theorem emitTrace_complete (w : Nat → Bool) (ops : List HalfStep) (s msgBank : Banks) (base : Nat)
    (hb : 0 < base) (hs : BanksStable base s) (hm : BanksStable base msgBank) :
    ∃ u, Agree base w u ∧ ∀ e ∈ (emitTrace ops s base msgBank).2, e.Holds u := by
  induction ops generalizing w base s with
  | nil => exact ⟨w, fun _ _ => rfl, by simp [emitTrace]⟩
  | cons op ops ih =>
    let cell := emitHalf s op base msgBank
    obtain ⟨v, huv, hv⟩ := write_half w s msgBank op base hb hs hm
    obtain ⟨u, hvu, hu⟩ := ih v cell.banks (base+95) (by omega)
      (stable_next hs op) (fun j => stable_weaken (hm j) (by omega))
    refine ⟨u, fun p hp => (huv _ hp).trans (hvu _ (by omega)), ?_⟩
    change ∀ e ∈ cell.equations ++ (emitTrace ops cell.banks (base+95) msgBank).2, e.Holds u
    intro e he
    exact (List.mem_append.mp he).elim (hv u hvu e) (hu e)

theorem initStable : BanksStable 897 inputState := by
  intro i
  have gf (f : Fin 16 → Bus) : (Vector.ofFn f).get i = f i := Vector.getElem_ofFn ..
  unfold inputState
  rw [gf]
  split
  · apply stable_pins; omega
  split
  · intro u w _
    rw [word_literal, word_literal]
  · apply stable_pins; have := i.isLt; omega

theorem msgStable : BanksStable 897 message := by
  intro i
  have gf (f : Fin 16 → Bus) : (Vector.ofFn f).get i = f i := Vector.getElem_ofFn ..
  unfold message
  rw [gf]
  apply stable_pins; have := i.isLt; omega

theorem imported_sat (b : Epoch.Matrices.Body) (es : List Equation) (w : Nat → Bool)
    (h : matchesRows b es.toArray = true) (hw : ∀ e ∈ es, e.Holds w) :
    b.LocalHolds w := by
  unfold matchesRows at h
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_finRange, forall_true_left] at h
  intro i
  have hi : i.val < es.length := by
    have := i.isLt
    have hs : b.a.offsets.size = es.length + 1 := by simpa using h.1.1.1
    omega
  let j : Fin es.toArray.size := ⟨i.val, by simpa using hi⟩
  have hx := h.2 j
  change (Epoch.Matrices.evalForm w (b.a.form j) && Epoch.Matrices.evalForm w (b.b.form j)) =
    Epoch.Matrices.evalForm w (b.c.form j)
  rw [hx.1.1, hx.1.2, hx.2, csr_eval, csr_eval, csr_eval]
  exact hw es[i.val] (List.getElem_mem hi)

/-- Completeness of an actual imported scalar compression matrix. Every
assignment to the 896 input pins extends to a satisfying local witness. -/
theorem checked_compression_complete (b : Epoch.Matrices.Body) (inputs : Nat → Bool)
    (hm : checkCompression b = .ok ()) :
    ∃ w, Agree 897 inputs w ∧ b.LocalHolds w := by
  let pair := emitTrace symbolicSteps inputState 897 message
  have exactBody := compared_exact b pair.2.toArray (outputs pair.1)
    (896 + 95 * symbolicSteps.length) (Array.range (pair.2.toArray.size+1)) 896 hm
  obtain ⟨w, hw, hs⟩ := emitTrace_complete inputs symbolicSteps inputState message 897 (by decide)
    initStable msgStable
  exact ⟨w,hw, imported_sat b pair.2 w exactBody.1 hs⟩

theorem bindInputs (input w : Nat → Bool) (a : Agree 897 input w) : cvWords w = cvWords input ∧
      stateWords w message = stateWords input message ∧ ∀ j, j < 4 → metaWord w j = metaWord input j := by
  refine ⟨?_,?_,?_⟩
  · funext i
    exact (stable_pins (base := 897) (ptr := 1+32*i.val) (by have := i.isLt; omega) input w a).symm
  · funext i
    exact (msgStable i input w a).symm
  · intro j hj
    exact (stable_pins (base := 897) (ptr := 769+32*j) (by omega) input w a).symm

/-- Precisely the low 256 BLAKE3 compression outputs can be obtained from
a satisfying witness that agrees with the specified CV/block/metadata pins. -/
theorem checked_compression_iff (b : Epoch.Matrices.Body) (input : Nat → Bool) (out : Fin 256 → Bool)
    (hm : checkCompression b = .ok ()) :
    (∃ w, Agree 897 input w ∧ b.LocalHolds w ∧
      ∀ i : Fin 256, Epoch.Matrices.evalForm w (b.output[i.val]?.getD #[]) = out i) ↔
    (∀ i : Fin 256, (compress (cvWords input) (stateWords input message)
      (metaWord input 0) (metaWord input 1) (metaWord input 2) (metaWord input 3)
      (Fin.ofNat 8 (i.val/32))).getLsbD (i.val%32) = out i) := by
  have result (w) (hw : b.LocalHolds w) (i : Fin 256) :=
    checked_compression_sound b w hm hw i
  constructor
  · rintro ⟨w, a, hw, ho⟩ i
    obtain ⟨cv,m,metadata⟩ := bindInputs input w a
    have hv := result w hw i
    rw [cv, m, metadata 0 (by decide), metadata 1 (by decide), metadata 2 (by decide), metadata 3 (by decide)] at hv
    exact hv.symm.trans (ho i)
  · intro ho
    obtain ⟨w,a,hw⟩ := checked_compression_complete b input hm
    refine ⟨w,a,hw,?_⟩
    intro i
    obtain ⟨cv,m,metadata⟩ := bindInputs input w a
    have hv := result w hw i
    rw [cv, m, metadata 0 (by decide), metadata 1 (by decide), metadata 2 (by decide), metadata 3 (by decide)] at hv
    exact hv.trans (ho i)


/-- The symbolic reference used by both physical encodings. -/
def reference := emitTrace symbolicSteps inputState 897 message
def referenceOutput := outputs reference.1

def digestBit (w : Nat → Bool) (p : Fin 256) : Bool :=
  (compress (cvWords w) (stateWords w message) (metaWord w 0) (metaWord w 1)
    (metaWord w 2) (metaWord w 3) (Fin.ofNat 8 (p.val/32))).getLsbD (p.val%32)

theorem reference_sound (w : Nat → Bool) (hs : ∀ e ∈ reference.2, e.Holds w) (p : Fin 256) :
    Epoch.Matrices.evalForm w (referenceOutput[p.val]?.getD #[]) = digestBit w p := by
  have ht := emitTrace_sound w symbolicSteps inputState message 897 hs
  change stateWords w reference.1 = _ at ht
  rw [full_schedule, input_words] at ht
  rw [referenceOutput, projections, ht]
  rfl

theorem reference_iff (input : Nat → Bool) (out : Fin 256 → Bool) :
    (∃ w, Agree 897 input w ∧ (∀ e ∈ reference.2, e.Holds w) ∧
      ∀ i : Fin 256, Epoch.Matrices.evalForm w (referenceOutput[i.val]?.getD #[]) = out i) ↔
    (∀ i : Fin 256, digestBit input i = out i) := by
  have result (w) (h : Agree 897 input w) (hs : ∀ e ∈ reference.2, e.Holds w) (i : Fin 256) :
      Epoch.Matrices.evalForm w (referenceOutput[i.val]?.getD #[]) = digestBit input i := by
    rw [reference_sound w hs, digestBit, digestBit]
    obtain ⟨cv,m,md⟩ := bindInputs input w h
    rw [cv,m,md 0 (by decide),md 1 (by decide),md 2 (by decide),md 3 (by decide)]
  constructor
  · rintro ⟨w,h,hs,ho⟩ i
    exact (result w h hs i).symm.trans (ho i)
  · intro ho
    obtain ⟨w,h,hs⟩ := emitTrace_complete input symbolicSteps inputState message 897 (by decide) initStable msgStable
    exact ⟨w,h,hs,fun i => (result w h hs i).trans (ho i)⟩

end HashBased.BLAKE3.Pins
