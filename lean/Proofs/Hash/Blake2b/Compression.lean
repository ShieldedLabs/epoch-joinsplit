import Proofs.Hash.Blake2b.Trace
import Circuit.Blake2
import Init.Data.Range.Lemmas
import Init.Data.List.Monadic

/-! Input, schedule and output binding for the emitted 64-bit BLAKE2b frame. -/
namespace Ironwood.R1CS.Circuit.RecoveryBlake2
open RecoveryJoinSplit.Blake2b PackedAdder

def cv (w : Nat → Bool) : Vector Word 8 := Vector.ofFn fun i => word w (input i.val)
def message (w : Nat → Bool) : Vector Word 16 := Vector.ofFn fun i => word w (input (8+i.val))

private def masked {α : Type} [Inhabited α] (f : α → α → α) (start : Array α) (count : α) (last : α) :=
  let s := start.set! 12 (f start[12]! count)
  s.set! 14 (f start[14]! last)

def initial : Array PinWord := masked xorBus
  ((Array.ofFn fun i : Fin 8 => input i.val) ++ iv.toArray.map (fun a => literal a.toNat)) (input 24) (input 25)

theorem initial_size : initial.size = 16 := by simp [initial,masked,Array.set!_eq_setIfInBounds]

private theorem readAt (w : Nat → Bool) (st : Array PinWord) (i : Nat) (hi : i < st.size) :
    (words w st)[i]! = word w st[i]! := by simp [words,getElem!_pos,hi]

private theorem mapMasked (w : Nat → Bool) (st : Array PinWord) (size : st.size = 16) (x y : PinWord) :
    words w (masked xorBus st x y) = masked (· ^^^ ·) (words w st) (word w x) (word w y) := by
  have h (i) (hi : i < 16) := readAt w st i (size ▸ hi)
  simp only [words,masked,Array.set!_eq_setIfInBounds,Array.map_setIfInBounds,readXor] at *
  simp only [h 12 (by decide),h 14 (by decide)]

theorem initialWords (w : Nat → Bool) (unit : w 0 = true) : words w initial =
    masked (· ^^^ ·) ((cv w).toArray ++ iv.toArray) (word w (input 24)) (word w (input 25)) := by
  rw [initial,mapMasked _ _ (by simp)]
  congr 1
  simp [words,cv,word,Array.map_append,Array.map_ofFn,Array.map_map,Function.comp_def,decodeLiteral unit]

private def startWords (cv : Vector Word 8) (n : Nat) (last : Bool) :=
  let v := cv.toArray ++ iv.toArray
  let v := v.set! 12 (v[12]! ^^^ BitVec.ofNat 64 n)
  let v := v.set! 13 (v[13]! ^^^ BitVec.ofNat 64 (n >>> 64))
  if last then v.set! 14 (~~~v[14]!) else v

def digest (cv : Vector Word 8) (st : Array Word) : Vector Word 8 :=
  Vector.ofFn fun i => cv.get i ^^^ st[i.val]! ^^^ st[i.val+8]!

private theorem specSchedule (cv : Vector Word 8) (m : Vector Word 16) (n : Nat) (last : Bool) :
    compress cv m n last = digest cv
      (schedule.foldl (wordG (fun i => m[i]!)) (startWords cv n last)) := by
  cases last <;>
    simp only [compress,startWords, Bool.false_eq_true,↓reduceIte,Std.Legacy.Range.forIn_eq_forIn_range',
      List.forIn_pure_yield_eq_foldl,Id.run_pure,pure_bind,List.foldl_flatMap,List.foldl_map,
      schedule,operation,wordG,digest] <;> rfl

private theorem setSame (v : Array Word) (i : Nat) (h : i < v.size) : v.set! i v[i]! = v := by
  simp [Array.set!_eq_setIfInBounds,Array.setIfInBounds,h]

private theorem wordBit (w : Nat → Bool) (b : PinWord) (i : Nat) (h : i < 64) :
    (word w b).getLsbD i = parity w (b i) := decode_bit w b h

attribute [local irreducible] word input cv message wordG initial

theorem start_sound (w : Nat → Bool) (unit : w 0 = true) (last : Bool)
    (flag : word w (input 25) = if last then ~~~(0 : Word) else 0) :
    words w initial = startWords (cv w) (word w (input 24)).toNat last := by
  rw [initialWords _ unit]
  let ctr := word w (input 24)
  have hi : ctr.toNat >>> 64 = 0 := by
    rw [Nat.shiftRight_eq_div_pow,Nat.div_eq_of_lt ctr.isLt]
  let raw := (cv w).toArray ++ iv.toArray
  let s := raw.set! 12 (raw[12]! ^^^ ctr)
  unfold startWords masked
  change s.set! 14 (raw[14]! ^^^ word w (input 25)) = _
  simp only [← show ctr = word w (input 24) from rfl,hi,BitVec.ofNat_toNat,BitVec.setWidth_eq,
    BitVec.xor_zero]
  change s.set! 14 (raw[14]! ^^^ word w (input 25)) =
    (if last then (s.set! 13 s[13]!).set! 14 (~~~(s.set! 13 s[13]!)[14]!) else s.set! 13 s[13]!)
  have at13 : 13 < s.size := by simp [s,raw]
  rw [setSame s 13 at13,flag]
  have at14 : 14 < s.size := by simp [s,raw]
  have old : s[14]! = raw[14]! := Array.getElem!_set!_ne raw 12 14 _ (by decide)
  rw [← old]
  cases last with
  | false =>
    simp only [Bool.false_eq_true,↓reduceIte]
    exact (congrArg (s.set! 14) (BitVec.xor_zero (x := s[14]!))).trans (setSame _ _ at14)
  | true =>
    simp only [↓reduceIte]
    exact congrArg (s.set! 14) (show s[14]! ^^^ ~~~0#64 = ~~~s[14]! by rw [BitVec.not_zero,BitVec.xor_allOnes])

/-- Symbolic digest bits in the order the frame returns them. -/
def digestBus (st : Array PinWord) (k : Nat) : List Nat :=
  let i := k/64
  xorBus (input i) (xorBus st[i]! st[i+8]!) (k%64)

theorem digestBit (w : Nat → Bool) (st : Array PinWord) (size : st.size = 16) (k : Fin 512) :
    parity w (digestBus st k) =
      ((digest (cv w) (words w st))[k.val/64]!).getLsbD (k.val%64) := by
  have hi : k.val/64 < 8 := by omega
  have lo : k.val/64 < st.size := by omega
  have up : k.val/64+8 < st.size := by omega
  unfold digestBus
  rw [← wordBit _ _ _ (show k.val%64 < 64 by omega)]
  rw [readXor,readXor]
  simp [digest,cv,Vector.get,getElem!_pos,hi,readAt _ _ _ lo,readAt _ _ _ up,BitVec.xor_assoc]

theorem replay_size (body : ChipBody) (ops : List Operation) (st : Array PinWord) (e : Nat) :
    (replay body ops st e).1.size = st.size := by
  induction ops generalizing st e with
  | nil => rfl
  | cons op ops ih => exact (ih _ _).trans (nextSize st op e)

private theorem sameMessages (w : Nat → Bool) (ops : List Operation) (st : Array Word)
    (bounds : ops.all (fun op => op.leftMessage < 16 && op.rightMessage < 16)) :
    ops.foldl (wordG (fun i => word w (input (8+i)))) st =
    ops.foldl (wordG (fun i => (message w)[i]!)) st := by
  induction ops generalizing st with
  | nil => simp only [List.foldl_nil]
  | cons op ops ih =>
    obtain ⟨here,tailOK⟩ := Bool.and_eq_true_iff.mp bounds
    obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp here
    have read (i : Nat) (h : decide (i < 16) = true) : (message w)[i]! = word w (input (8+i)) := by
      simp [message,getElem!_pos,of_decide_eq_true h]
    simp only [List.foldl_cons,ih _ tailOK,wordG,read _ a,read _ b]

private theorem scheduleBounds : schedule.all (fun op => op.leftMessage < 16 && op.rightMessage < 16) := by decide

private theorem traceWords {w : Nat → Bool} {body : ChipBody} (sat : body.LocalHolds w) (unit : w 0 = true)
    (h : (replay body schedule initial 0).2) (last : Bool)
    (flag : word w (input 25) = if last then ~~~(0 : Word) else 0) :
    digest (cv w) (words w (replay body schedule initial 0).1) =
      compress (cv w) (message w) (word w (input 24)).toNat last := by
  rw [specSchedule,replay_sound sat unit _ _ _ initial_size h,start_sound w unit last flag,
    sameMessages _ _ _ scheduleBounds]

def outputBit (chip : ChipDef) (k : Fin 512) : List Nat :=
  (chip.output[k.val]?.getD #[]).toList

def checkOutput (chip : ChipDef) (st : Array PinWord) (k : Fin 512) : Bool :=
  let out := outputBit chip k
  if k.val < 160 then
    let p := 38529+k.val
    (out == [p]) && gateAt chip.body (36864+k.val) [0] (p :: digestBus st k.val) []
  else decide (out.Perm (digestBus st k.val))

def check (chip : ChipDef) : Bool :=
  let t := replay chip.body schedule initial 0
  t.2 && (List.finRange 512).all (checkOutput chip t.1)

private theorem permParity (w : Nat → Bool) {xs ys : List Nat} (p : xs.Perm ys) : parity w xs = parity w ys := by
  induction p with
  | nil => rfl
  | cons _ _ ih => simp [parity,ih]
  | swap x y xs => simp [parity,Bool.xor_left_comm]
  | trans _ _ a b => exact a.trans b

/-- For every satisfying assignment to the actual checked frame, the declared
affine output denotes the exact 512 bits of the independent compression. -/
theorem sound {chip : ChipDef} (h : check chip) {w : Nat → Bool} (sat : chip.body.LocalHolds w)
    (unit : w 0 = true) (last : Bool) (flag : word w (input 25) = if last then ~~~(0 : Word) else 0)
    (k : Fin 512) :
    parity w (outputBit chip k) = ((compress (cv w) (message w) (word w (input 24)).toNat last)[k.val/64]!).getLsbD (k.val%64) := by
  obtain ⟨rounds,outputs⟩ := Bool.and_eq_true_iff.mp h
  let st := (replay chip.body schedule initial 0).1
  have hb := List.all_eq_true.mp outputs k (List.mem_finRange k)
  have size : st.size = 16 := (replay_size ..).trans initial_size
  rw [← traceWords sat unit rounds last flag,← digestBit w st size k]
  unfold checkOutput at hb
  by_cases lo : k.val < 160
  · simp only [lo,↓reduceIte,Bool.and_eq_true,beq_iff_eq] at hb
    have gate := gateAt_sound hb.2 sat
    simpa [hb.1,parity,unit] using gate
  · exact permParity w (of_decide_eq_true (by simpa only [lo,↓reduceIte] using hb))

/-- Lift the local theorem to an active instance of the supplied frame group. -/
theorem placed {C : ChipCircuit} {pub : Witness C.publicWords} {W : Witness C.numWords}
    (sat : C.Satisfies pub W) (layout : checkFramePlacement C.numPackets 0 C.groups.toList)
    {g : ChipGroup} (member : g ∈ C.groups.toList) {i : Nat} (active : i < g.invocations)
    {chip : ChipDef} (body : g.body = chip.body) (h : check chip)
    (last : Bool) (flag : word (g.pinVal W i) (input 25) = if last then ~~~(0 : Word) else 0)
    (k : Fin 512) :
    let w := g.pinVal W i
    parity w (outputBit chip k) = ((compress (cv w) (message w) (word w (input 24)).toNat last)[k.val/64]!).getLsbD (k.val%64) :=
  sound (w := g.pinVal W i) h (body ▸ C.frameHolds_of_checkedPlacement layout sat member active) sat.1.2.2.1 last flag k

end Ironwood.R1CS.Circuit.RecoveryBlake2
