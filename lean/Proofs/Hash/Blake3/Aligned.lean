import Proofs.Hash.Blake3.Soundness
import Proofs.Compiler.Placement.Frames
import Circuit.Blake3

/-! Certification of the paired, word-aligned BLAKE3 compression frame shared by the
transaction circuits. The proof visits half-Gs in specification order. Physical addresses
select the appropriate lane of each pair, so the mathematical trace need not be reordered. -/
namespace Ironwood.R1CS.Circuit.Blake3.Aligned
open HashBased.BLAKE3 HashBased.BLAKE3.Pins

private def checkGate (body : ChipBody) (e : Nat) (g : Equation) : Bool :=
  decide (e < 64 * body.packets) && body.localA.pins e == g.a.toArray &&
    body.localB.pins e == g.b.toArray && body.localC.pins e == g.c.toArray

private theorem gate_sound {body : ChipBody} {w : Nat → Bool} (holds : body.LocalHolds w)
    (unit : w 0 = true) {e : Nat} {g : Equation} (ok : checkGate body e g) : g.Holds w := by
  simp only [checkGate, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at ok
  obtain ⟨⟨⟨he, ha⟩, hb⟩, hc⟩ := ok
  have h := holds ⟨e,he⟩
  change ((_ : Array Nat).foldl _ false && (_ : Array Nat).foldl _ false) = _ at h
  simp only [ChipBody.evalLocal, ChipBody.csr, ha, hb, hc] at h
  have ev (xs : Pins.Form) :
      xs.toArray.foldl (fun v i => v ^^ w i) false = eval w xs := by
    rw [← csr_eval]
    unfold Epoch.Matrices.evalForm
    have f : (fun v i => v ^^ (if i = 0 then true else w i)) = (fun (v : Bool) i => v ^^ w i) := by
      funext v i; split <;> simp_all
    rw [f]
  exact (by simpa only [Equation.Holds, ← ev] using h)

-- Four successive specification half-Gs use the first and second halves of the
-- two independent mixes. Each of the three additions occupies 32 adjacent gates.
private def start (h : Nat) := h / 4 * 384 + h % 2 * 192 + h % 4 / 2 * 32
private def physical (h lane : Nat) := start h + lane / 32 * 64 + lane % 32
private def cell (s : Banks) (op : HalfStep) (h : Nat) :=
  let base := 897 + start h
  emitHalfAt s op (pins base) (pins (base+64)) (pins (base+128)) message

private def inspect (body : ChipBody) : List HalfStep → Banks → Nat → Banks × Bool
  | [], s, _ => (s, true)
  | op :: ops, s, h =>
    let here := cell s op h
    let tail := inspect body ops here.banks (h+1)
    (tail.1, (here.equations.zipIdx.all fun (g,i) => checkGate body (physical h i) g) && tail.2)

private theorem inspect_sound {body : ChipBody} {w : Nat → Bool}
    (holds : body.LocalHolds w) (unit : w 0 = true) (ops : List HalfStep) (s : Banks) (h : Nat)
    (ok : (inspect body ops s h).2 = true) :
    stateWords w (inspect body ops s h).1 =
      (ops.map (bindMessage w message)).foldl advance (stateWords w s) := by
  induction ops generalizing s h with
  | nil => rfl
  | cons op ops ih =>
    simp only [inspect, Bool.and_eq_true] at ok
    obtain ⟨localOK,tailOK⟩ := ok
    have step : stateWords w (cell s op h).banks = advance (stateWords w s) (bindMessage w message op) := emitHalfAt_sound w s message op (pins (897+start h))
      (pins (897+start h+64)) (pins (897+start h+128)) (by
        intro g hg
        obtain ⟨i,hi,eq⟩ := List.getElem_of_mem hg
        apply gate_sound (e := physical h i) holds unit
        exact List.all_eq_true.mp localOK (g,i)
          ((List.mk_mem_zipIdx_iff_getElem? (l := (cell s op h).equations)).mpr
            (List.getElem?_eq_some_iff.mpr ⟨hi,eq⟩)))
    simp only [inspect, List.map_cons, List.foldl_cons]
    exact (ih (cell s op h).banks (h+1) tailOK).trans
      (congrArg (fun st => (ops.map (bindMessage w message)).foldl advance st) step)

def outputPin (p : Fin 256) : Nat := 1 + 896 + 7*16*96 + p.val
private def outputGate (s : Banks) (p : Fin 256) : Equation :=
  ⟨[0], add [outputPin p] (outputForm s p), []⟩

def check (body : ChipBody) : Bool :=
  let trace := inspect body symbolicSteps inputState 0
  trace.2 && (List.finRange 256).all fun i => checkGate body (7*16*96+i.val) (outputGate trace.1 i)

/-- Any satisfying frame that passes the matrix check returns the specified BLAKE3
compression result on its 896 input pins, for arbitrary chaining value, block and flags. -/
theorem sound {body : ChipBody} {w : Nat → Bool} (ok : check body = true)
    (holds : body.LocalHolds w) (unit : w 0 = true) (p : Fin 256) :
    w (outputPin p) = (compress (cvWords w) (stateWords w message) (metaWord w 0)
      (metaWord w 1) (metaWord w 2) (metaWord w 3) (Fin.ofNat 8 (p.val/32))).getLsbD (p.val%32) := by
  obtain ⟨traceOK, outOK⟩ := Bool.and_eq_true_iff.mp ok
  let s := (inspect body symbolicSteps inputState 0).1
  have tr := inspect_sound holds unit symbolicSteps inputState 0 traceOK
  change stateWords w s = _ at tr
  rw [full_schedule, input_words] at tr
  have g := gate_sound holds unit (List.all_eq_true.mp outOK p (List.mem_finRange p))
  change (outputGate s p).Holds w at g
  simp only [outputGate, Equation.Holds, eval_add, eval, ite_true, Bool.xor_false, Bool.true_and] at g
  have bit : w (outputPin p) = eval w (outputForm s p) := by
    have pos : outputPin p ≠ 0 := by simp [outputPin]
    simpa [pos] using g
  rw [bit, ← csr_eval]
  have proj := projections s w p
  simpa only [outputs, Array.getElem?_ofFn, p.isLt, ↓reduceDIte, Option.getD_some, tr, compress] using proj

/-- The output interface is checked as well as the matrices, since consumers use the
declared result buses when wiring this chip into a transaction. -/
def checkChip (chip : ChipDef) : Bool :=
  check chip.body && chip.inputBits == 896 && chip.calls.isEmpty &&
    chip.output == Array.ofFn (fun p : Fin 256 => #[outputPin p])

theorem returned_bit {chip : ChipDef} {w : Nat → Bool} (ok : checkChip chip)
    (holds : chip.body.LocalHolds w) (unit : w 0 = true) (p : Fin 256) :
    ((chip.output[p.val]?.getD #[]).foldl (fun acc pin => acc ^^ w pin) false) =
      (compress (cvWords w) (stateWords w message) (metaWord w 0) (metaWord w 1)
        (metaWord w 2) (metaWord w 3) (Fin.ofNat 8 (p.val/32))).getLsbD (p.val%32) := by
  simp only [checkChip, Bool.and_eq_true, beq_iff_eq] at ok
  simpa [ok.2, p.isLt] using sound ok.1.1.1 holds unit p

/-- Global R1CS satisfaction implies the BLAKE3 output at every invocation in a
checked compression group. Public word zero supplies the circuit's constant one. -/
theorem placed_sound (C : ChipCircuit) (layout : checkFramePlacement C.numPackets 0 C.groups.toList)
    {pub : Witness C.publicWords} {W : Witness C.numWords} (sat : C.Satisfies pub W)
    {g : ChipGroup} (hg : g ∈ C.groups.toList) {i : Nat} (hi : i < g.invocations)
    (checked : check g.body) (p : Fin 256) :
    let w := g.pinVal W i
    w (outputPin p) = (compress (cvWords w) (stateWords w message) (metaWord w 0)
      (metaWord w 1) (metaWord w 2) (metaWord w 3) (Fin.ofNat 8 (p.val/32))).getLsbD (p.val%32) :=
  sound checked (C.frameHolds_of_checkedPlacement layout sat hg hi) sat.1.2.2.1 p

end Ironwood.R1CS.Circuit.Blake3.Aligned
