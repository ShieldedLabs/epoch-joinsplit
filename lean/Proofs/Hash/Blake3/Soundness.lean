import Proofs.Hash.Blake3.Pins
import Mathlib.Tactic.IntervalCases

set_option maxHeartbeats 1000000

namespace HashBased.BLAKE3.Pins

def stateWords (w : Nat → Bool) (s : Banks) : State := fun i => word w (s.get i)
def bindMessage (w : Nat → Bool) (msgBank : Banks) (op : HalfStep) : HalfStep :=
  {op with m := stateWords w msgBank (Fin.ofNat 16 op.m.toNat)}

private theorem eval_set (w : Nat → Bool) (s : Banks) (k : Slots) (a b c d : Bus) :
    stateWords w (Vector.ofFn (fun i : Fin 16 =>
      if i = k.1 then a else if i = k.2.1 then b else if i = k.2.2.1 then c else
      if i = k.2.2.2 then d else s.get i)) =
    replace (stateWords w s) k ⟨word w a,word w b,word w c,word w d⟩ := by
  funext i
  unfold stateWords replace
  have getFn {α : Type} (f : Fin 16 → α) : (Vector.ofFn f).get i = f i :=
    Vector.getElem_ofFn ..
  rw [getFn]
  by_cases ha : i = k.1 <;> simp only [ha, ↓reduceIte]
  by_cases hb : i = k.2.1 <;> simp only [hb, ↓reduceIte]
  by_cases hc : i = k.2.2.1 <;> simp only [hc, ↓reduceIte]
  by_cases hd : i = k.2.2.2 <;> simp only [hd, ↓reduceIte]

theorem emitHalfAt_sound (w : Nat → Bool) (s msgBank : Banks) (op : HalfStep) (mid md mb : Bus)
    (h : ∀ e ∈ (emitHalfAt s op mid md mb msgBank).equations, e.Holds w) :
    stateWords w (emitHalfAt s op mid md mb msgBank).banks =
      advance (stateWords w s) (bindMessage w msgBank op) := by
  rcases op with ⟨⟨a,b,c,d⟩,m,rd,rb⟩
  let outA := xorBus md (s.get d)
  let outD := rotate md rd
  let outC := xorBus mb (s.get b)
  let outB := rotate mb rb
  let msg := msgBank.get (Fin.ofNat 16 m.toNat)
  change ∀ e ∈ (addRows (s.get a) (s.get b) mid ++ addRows mid msg outA ++
    addRows (s.get c) outD outC), e.Holds w at h
  have h1 : word w mid = word w (s.get a) + word w (s.get b) := (rows_iff ..).mp
    (fun e he => h e (List.mem_append_left _ (List.mem_append_left _ he)))
  have h2 : word w outA = word w mid + word w msg := (rows_iff ..).mp
    (fun e he => h e (List.mem_append_left _ (List.mem_append_right _ he)))
  have h3 : word w outC = word w (s.get c) + word w outD := (rows_iff ..).mp
    (fun e he => h e (List.mem_append_right _ he))
  have localHalf : HalfEq (select (stateWords w s) (a,b,c,d)) (word w msg) rd rb
    ⟨word w outA,word w outB,word w outC,word w outD⟩ := by
    refine ⟨word w mid, word w md, word w mb, (lanes_iff ..).mpr ((addEq_iff ..).mpr h1), ?_, ?_, ?_⟩
    · apply (lanes_iff ..).mpr
      apply (addEq_iff ..).mpr
      simpa only [outA, word_xor, select, stateWords] using h2
    · apply (lanes_iff ..).mpr
      apply (addEq_iff ..).mpr
      simpa only [outC, outD, word_xor, word_rotate, select, stateWords] using h3
    · simp only [outA, outB, outC, outD, word_xor, word_rotate, select, stateWords]
  have he := eval_set w s (a,b,c,d) outA outB outC outD
  exact he.trans (congrArg (replace (stateWords w s) (a,b,c,d)) ((halfEq_iff ..).mp localHalf))

theorem emitHalf_sound (w : Nat → Bool) (s msgBank : Banks) (op : HalfStep) (base : Nat)
    (h : ∀ e ∈ (emitHalf s op base msgBank).equations, e.Holds w) :
    stateWords w (emitHalf s op base msgBank).banks =
      advance (stateWords w s) (bindMessage w msgBank op) :=
  emitHalfAt_sound w s msgBank op _ _ _ h

theorem emitTrace_sound (w : Nat → Bool) (ops : List HalfStep) (s msgBank : Banks) (base : Nat)
    (h : ∀ e ∈ (emitTrace ops s base msgBank).2, e.Holds w) :
    stateWords w (emitTrace ops s base msgBank).1 =
      (ops.map (bindMessage w msgBank)).foldl advance (stateWords w s) := by
  induction ops generalizing base s with
  | nil => rfl
  | cons op rest ih =>
    let cell := emitHalf s op base msgBank
    change ∀ e ∈ cell.equations ++ (emitTrace rest cell.banks (base+95) msgBank).2, e.Holds w at h
    have hrest := ih cell.banks (base+95) (fun e he => h e (List.mem_append_right _ he))
    have hone := emitHalf_sound w s msgBank op base (fun e he => h e (List.mem_append_left _ he))
    simp only [emitTrace, List.map_cons, List.foldl_cons]
    calc
      _ = (rest.map (bindMessage w msgBank)).foldl advance (stateWords w cell.banks) := hrest
      _ = _ := congrArg (fun st => (rest.map (bindMessage w msgBank)).foldl advance st) hone


private theorem list_fold (w : Nat → Bool) (f : List Nat) (z : Bool) :
    f.foldl (fun acc p => acc ^^ (if p = 0 then true else w p)) z = (z ^^ eval w f) := by
  induction f generalizing z with
  | nil => simp [eval]
  | cons p ps ih => simp only [List.foldl_cons, ih, eval, Bool.xor_assoc]

theorem csr_eval (w : Nat → Bool) (f : Form) : Epoch.Matrices.evalForm w f.toArray = eval w f := by
  simp only [Epoch.Matrices.evalForm, List.foldl_toArray, list_fold, Bool.false_xor]

theorem imported_rows (b : Epoch.Matrices.Body) (es : List Equation) (w : Nat → Bool)
    (h : matchesRows b es.toArray = true) (hw : b.LocalHolds w) :
    ∀ e ∈ es, e.Holds w := by
  unfold matchesRows at h
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_finRange, forall_true_left] at h
  intro e he
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem he
  let j : Fin es.toArray.size := ⟨i, by simpa using hi⟩
  have hx := h.2 j
  have hs : i < b.a.offsets.size - 1 := by rw [h.1.1.1]; simpa using hi
  have hv := hw ⟨i,hs⟩
  change (Epoch.Matrices.evalForm w (b.a.form j) && Epoch.Matrices.evalForm w (b.b.form j)) =
    Epoch.Matrices.evalForm w (b.c.form j) at hv
  rw [hx.1.1, hx.1.2, hx.2, csr_eval, csr_eval, csr_eval] at hv
  exact hv

theorem bind_schedule (w : Nat → Bool) (bank : Banks) (n : Nat) (m : State) :
    (schedule n m).map (bindMessage w bank) =
    schedule n (fun i => stateWords w bank (Fin.ofNat 16 (m i).toNat)) := by
  induction n generalizing m with
  | zero => rfl
  | succ n ih =>
    rw [schedule, schedule, List.map_append, ih]
    rfl

theorem word_literal (w : Nat → Bool) (v : Word) : word w (literal v) = v := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [word_bit w _ i hi]
  simp only [literal, Vector.getElem_ofFn]
  cases v.getLsbD i <;> simp [eval]

def cvWords (w : Nat → Bool) : Fin 8 → Word := fun i => word w (pins (1+32*i.val))
def metaWord (w : Nat → Bool) (j : Nat) : Word := word w (pins (769+32*j))

theorem input_words (w : Nat → Bool) : stateWords w inputState =
    initial (cvWords w) (metaWord w 0) (metaWord w 1) (metaWord w 2) (metaWord w 3) := by
  funext i
  obtain ⟨i,hi⟩ := i
  have gf (f : Fin 16 → Bus) (j : Fin 16) : (Vector.ofFn f).get j = f j := Vector.getElem_ofFn ..
  interval_cases i <;> simp only [initial, stateWords, inputState, gf] <;> first | rfl | apply word_literal

theorem full_schedule (w : Nat → Bool) :
    symbolicSteps.map (bindMessage w message) = schedule 7 (stateWords w message) := by
  rw [symbolicSteps, bind_schedule]
  congr 1
  funext i
  congr 1
  apply Fin.ext
  change (i.val % 2^32) % 16 = i.val
  have := i.isLt
  omega

theorem projections (s : Banks) (w : Nat → Bool) (p : Fin 256) :
    Epoch.Matrices.evalForm w ((outputs s)[p.val]?.getD #[]) =
    (digest (stateWords w s) (Fin.ofNat 8 (p.val/32))).getLsbD (p.val%32) := by
  simp only [outputs, Array.getElem?_ofFn, p.isLt, ↓reduceDIte, Option.getD_some, csr_eval]
  unfold digest outputForm stateWords
  simp only [eval_add, BitVec.getLsbD_xor, word_bit w _ (p.val % 32) (Nat.mod_lt _ (by decide))]
  rfl

/-- The actual returned bit from an artifact that passed the exact pin-map
comparison, for any satisfying local frame assignment. -/
theorem checked_compression_sound (b : Epoch.Matrices.Body) (w : Nat → Bool)
    (hm : checkCompression b = .ok ()) (hw : b.LocalHolds w) (p : Fin 256) :
    Epoch.Matrices.evalForm w (b.output[p.val]?.getD #[]) =
    (compress (cvWords w) (stateWords w message) (metaWord w 0) (metaWord w 1)
      (metaWord w 2) (metaWord w 3) (Fin.ofNat 8 (p.val / 32))).getLsbD (p.val % 32) := by
  let pair := emitTrace symbolicSteps inputState 897 message
  have exactBody := compared_exact b pair.2.toArray (outputs pair.1)
    (896 + 95 * symbolicSteps.length) (Array.range (pair.2.toArray.size+1)) 896 hm
  have htrace := emitTrace_sound w symbolicSteps inputState message 897 (imported_rows b pair.2 w exactBody.1 hw)
  change stateWords w pair.1 = _ at htrace
  rw [full_schedule, input_words] at htrace
  rw [exactBody.2, projections, htrace]
  rfl

end HashBased.BLAKE3.Pins
