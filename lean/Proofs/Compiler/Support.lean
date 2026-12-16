import Model

namespace Ironwood.R1CS

/-- Check pin bounds once per sparse matrix. The placement scan uses each frame's
declared witness span, so a reference past that span must invalidate the certificate. -/
def ChipBody.checkPinBounds (body : ChipBody) : Bool :=
  [Side.a, .b, .c].all fun side =>
    (body.csr side).columns.all fun pin => pin ≤ 64 * body.usedWords

private theorem lane_support {covered : Nat → Prop} {g : ChipGroup} (unit : covered 0)
    (bounds : g.body.checkPinBounds)
    (span : ∀ i < g.invocations, ∀ off < g.body.usedWords, covered (g.wordBase+i*g.body.wordStride+off))
    (side : Side) (r : Nat) (k : Fin 64) : ∀ ref ∈ g.laneForm side r k, covered ref.word := by
  intro ref h
  unfold ChipGroup.laneForm at h
  split at h <;> simp at h
  obtain ⟨active,pin,inForm,rfl⟩ := h
  unfold CSR.pins at inForm
  obtain ⟨n,hn,found⟩ := Array.mem_extract_iff_getElem.mp inForm
  have sides : side ∈ [Side.a,.b,.c] := by cases side <;> simp
  have bound : pin ≤ 64*g.body.usedWords := by
    rw [← found]
    exact of_decide_eq_true (Array.all_eq_true.mp (List.all_eq_true.mp bounds side sides) _ (by omega))
  by_cases zero : pin = 0
  · simpa [ChipGroup.pinRef,zero] using unit
  · simp only [ChipGroup.pinRef,zero,↓reduceIte]
    exact span _ (by assumption) _ (by omega)

abbrev CoveredForm (covered : Nat → Prop) (f : BitForm) := ∀ ref ∈ f, covered ref.word

private theorem port_support {covered : Nat → Prop} {port : Port} (unit : covered 0)
    (words : ∀ w ∈ port.words, covered w) (runs : ∀ r ∈ port.runs, covered r.word)
    (k : Fin 64) : CoveredForm covered (port.toPacketRow k) := by
  unfold Port.toPacketRow
  apply Array.foldl_induction (fun _ a => CoveredForm covered a)
  · apply Array.foldl_induction (fun _ a => CoveredForm covered a)
    · split <;> simp [CoveredForm,unit]
    · intro i a old ref h
      rcases Array.mem_push.mp h with h | rfl
      · exact old ref h
      · exact words _ (Array.getElem_mem ..)
  · intro i a old
    split
    · intro ref h
      rcases Array.mem_push.mp h with h | rfl
      · exact old ref h
      · exact runs _ (Array.getElem_mem ..)
    · exact old

/-- Covering every declared frame span, port word, port run and the affine unit
covers every bit reference in the lowered relation, including its empty tail ports. -/
theorem ChipCircuit.compiledSupport {C : ChipCircuit} {covered : Nat → Prop} (unit : covered 0)
    (bounds : ∀ g ∈ C.groups, g.body.checkPinBounds = true)
    (span : ∀ g ∈ C.groups, ∀ i < g.invocations, ∀ off < g.body.usedWords,
      covered (g.wordBase+i*g.body.wordStride+off))
    (words : ∀ p ∈ C.ports, ∀ w ∈ p.words, covered w)
    (runs : ∀ p ∈ C.ports, ∀ r ∈ p.runs, covered r.word) :
    (∀ r : Fin C.numPackets, ∀ k,
      CoveredForm covered (C.toInstance.a r k) ∧ CoveredForm covered (C.toInstance.b r k) ∧
      CoveredForm covered (C.toInstance.c r k)) ∧
    (∀ p : Fin C.numPorts, ∀ k, CoveredForm covered (C.toInstance.copy p k)) := by
  have packets (s : Side) (r : Nat) (k : Fin 64) : CoveredForm covered
      (C.groups.foldl (fun acc g => acc ++ g.laneForm s r k) #[]) := by
    apply Array.foldl_induction (fun _ a => CoveredForm covered a)
    · simp [CoveredForm]
    · intro i a old ref h
      rcases Array.mem_append.mp h with h | h
      · exact old ref h
      · exact lane_support unit (bounds _ (Array.getElem_mem ..)) (span _ (Array.getElem_mem ..)) s r k ref h
  refine ⟨fun r k => ⟨packets .a r.val k,packets .b r.val k,packets .c r.val k⟩,?_⟩
  intro p k
  change CoveredForm covered ((C.ports[p.val]?.getD ⟨#[],#[],0#64⟩).toPacketRow k)
  cases h : C.ports[p.val]? with
  | none => exact port_support unit (by simp) (by simp) k
  | some port =>
    have member := Array.mem_of_getElem? h
    exact port_support unit (words _ member) (runs _ member) k

end Ironwood.R1CS
