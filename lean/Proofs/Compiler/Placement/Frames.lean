import Proofs.Compiler.LocalConstraints

namespace Ironwood.R1CS

/-- Exclusive end of the packet interval allocated to all invocations of a chip. -/
def ChipGroup.packetEnd (g : ChipGroup) : Nat :=
  g.packetBase + g.invocations * g.body.packets

/-- Linear scan of the placement used by the circuit compiler. Allows alignment
gaps and empty groups. The final cursor must fit the packet domain. -/
def checkFramePlacement (limit : Nat) : Nat → List ChipGroup → Bool
  | cursor, [] => decide (cursor ≤ limit)
  | cursor, g :: gs => decide (cursor ≤ g.packetBase) && checkFramePlacement limit g.packetEnd gs

private theorem packetEnd_ge (g : ChipGroup) : g.packetBase ≤ g.packetEnd := by
  unfold ChipGroup.packetEnd; omega

private theorem cursor_le_limit {limit cursor : Nat} {gs : List ChipGroup}
    (hc : checkFramePlacement limit cursor gs = true) : cursor ≤ limit := by
  induction gs generalizing cursor with
  | nil => exact of_decide_eq_true hc
  | cons a rest ih =>
    obtain ⟨hbase, htail⟩ := Bool.and_eq_true_iff.mp hc
    exact Nat.le_trans (of_decide_eq_true hbase) (Nat.le_trans (packetEnd_ge a) (ih htail))

private theorem placement_bounds {limit cursor : Nat} {gs : List ChipGroup}
    (hc : checkFramePlacement limit cursor gs = true) {g : ChipGroup} (hg : g ∈ gs) :
    cursor ≤ g.packetBase ∧ g.packetEnd ≤ limit := by
  induction gs generalizing cursor with
  | nil => simp at hg
  | cons a rest ih =>
    obtain ⟨hbase, htail⟩ := Bool.and_eq_true_iff.mp hc
    have hb := of_decide_eq_true hbase
    rcases List.mem_cons.mp hg with rfl | hm
    · exact ⟨hb, cursor_le_limit htail⟩
    · obtain ⟨h₁,h₂⟩ := ih htail hm
      exact ⟨Nat.le_trans hb (Nat.le_trans (packetEnd_ge a) h₁), h₂⟩

private theorem form_after {g : ChipGroup} {r : Nat} (hr : g.packetEnd ≤ r) (s : Side) (k : Fin 64) :
    g.laneForm s r k = #[] := by
  have hb := Nat.le_trans (packetEnd_ge g) hr
  have hi : g.invocations ≤ (r - g.packetBase) / g.body.packets := by
    apply (Nat.le_div_iff_mul_le (Nat.two_pow_pos _)).mpr
    unfold ChipGroup.packetEnd at hr
    change g.invocations * g.body.packets ≤ r - g.packetBase
    omega
  simp [ChipGroup.laneForm, Nat.not_lt.mpr hb, Nat.not_lt.mpr hi]

private def groupForms (s : Side) (r : Nat) (k : Fin 64) (gs : List ChipGroup) (acc : BitForm) :=
  gs.foldl (fun a g => a ++ g.laneForm s r k) acc

private theorem forms_before {limit cursor : Nat} {gs : List ChipGroup}
    (hc : checkFramePlacement limit cursor gs = true) (s : Side) (k : Fin 64)
    {r : Nat} (hr : r < cursor) (acc : BitForm) : groupForms s r k gs acc = acc := by
  induction gs generalizing cursor with
  | nil => rfl
  | cons a rest ih =>
    obtain ⟨hbase, ht⟩ := Bool.and_eq_true_iff.mp hc
    have hlt := Nat.lt_of_lt_of_le hr (of_decide_eq_true hbase)
    change groupForms s r k rest (acc ++ a.laneForm s r k) = acc
    simpa [ChipGroup.laneForm, hlt] using ih ht (Nat.lt_of_lt_of_le hlt (packetEnd_ge a))

private theorem forms_on_group {limit cursor : Nat} {gs : List ChipGroup}
    (hc : checkFramePlacement limit cursor gs = true) {g : ChipGroup} (hm : g ∈ gs)
    {r : Nat} (hl : g.packetBase ≤ r) (hr : r < g.packetEnd) (s : Side) (k : Fin 64) :
    groupForms s r k gs #[] = g.laneForm s r k := by
  induction gs generalizing cursor with
  | nil => simp at hm
  | cons a rest ih =>
    obtain ⟨_, ht⟩ := Bool.and_eq_true_iff.mp hc
    change groupForms s r k rest (#[] ++ a.laneForm s r k) = _
    rw [Array.empty_append]
    rcases List.mem_cons.mp hm with rfl | hmem
    · exact forms_before ht s k hr _
    · rw [form_after (Nat.le_trans (placement_bounds ht hmem).1 hl)]
      exact ih ht hmem

/-- Global satisfaction implies the actual chip constraints at every placed
frame invocation. The only placement premise is the computable interval scan. -/
theorem ChipCircuit.frameHolds_of_checkedPlacement (C : ChipCircuit)
    (checked : checkFramePlacement C.numPackets 0 C.groups.toList = true)
    {pub : Witness C.publicWords} {W : Witness C.numWords} (sat : C.Satisfies pub W)
    {g : ChipGroup} (hg : g ∈ C.groups.toList) {i : Nat} (hi : i < g.invocations) :
    g.body.LocalHolds (g.pinVal W i) := by
  apply C.localHolds_of_satisfies sat g (placement_bounds checked hg).2 _ hi
  intro r k h₀ h₁
  have he (s : Side) := forms_on_group checked hg h₀ h₁ s k
  simp only [groupForms, Array.foldl_toList] at he
  exact ⟨congrArg (evalBitForm W) (he .a), congrArg (evalBitForm W) (he .b),
    congrArg (evalBitForm W) (he .c)⟩

end Ironwood.R1CS
