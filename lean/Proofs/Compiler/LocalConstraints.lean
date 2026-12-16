import Model

/-!
# Basic Lemmas, Decidability & Chip-Group Soundness for `Ironwood.R1CS`

All proofs and decidability instances live under `Proofs/` so `Model.lean` stays
purely declarative and theorem-free.
-/

namespace Ironwood.R1CS

private theorem testBit_foldl_or_shift (lane : Fin 64 → Bool) (i : Fin 64) :
    ∀ (l : List (Fin 64)) (acc : Nat),
      ((l.foldl (fun a k => if lane k then a ||| (1 <<< k.val) else a) acc).testBit i.val) =
        (acc.testBit i.val || (l.any fun k => decide (k = i) && lane k)) := by
  intro l
  induction l with
  | nil => intro acc; simp
  | cons k ks ih =>
    intro acc
    simp only [List.foldl_cons, List.any_cons, ih]
    by_cases hk : lane k = true
    · simp only [hk, ↓reduceIte, Bool.and_true, ← Bool.or_assoc]
      congr 1
      rw [Nat.testBit_or, Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow]
      by_cases hki : k = i
      · subst hki; simp
      · have hne : k.val ≠ i.val := fun h => hki (Fin.ext h)
        simp [hki, hne]
    · simp only [Bool.not_eq_true] at hk
      simp [hk]

@[simp] theorem getLsbD_pack64 (lane : Fin 64 → Bool) (i : Fin 64) :
    (pack64 lane).getLsbD i.val = lane i := by
  unfold pack64
  rw [BitVec.getLsbD_ofNat]
  simp only [i.isLt, testBit_foldl_or_shift, Nat.zero_testBit, Bool.false_or]
  suffices ∀ l : List (Fin 64), l.Nodup →
      (l.any fun k => decide (k = i) && lane k) = (decide (i ∈ l) && lane i) by
    rw [this (List.finRange 64) (List.nodup_finRange 64)]
    simp [List.mem_finRange]
  intro l hl
  induction l with
  | nil => simp
  | cons k ks ih =>
    rcases List.nodup_cons.mp hl with ⟨_, hnodup⟩
    simp only [List.any_cons, List.mem_cons, ih hnodup]
    by_cases hki : k = i
    · subst hki; cases lane k <;> simp
    · have hik : i ≠ k := Ne.symm hki
      by_cases hmem : i ∈ ks <;> cases lane i <;> simp [hki, hik, hmem]

@[simp] theorem evalPacketRow_getLsbD {n : Nat} (W : Witness n) (row : PacketRow) (k : Fin 64) :
    (evalPacketRow W row).getLsbD k.val = evalBitForm W (row k) := by
  unfold evalPacketRow
  exact getLsbD_pack64 _ k

@[simp] theorem evalBitForm_empty {n : Nat} (W : Witness n) :
    evalBitForm W #[] = false := rfl

theorem evalBitForm_append {n : Nat} (W : Witness n) (xs ys : BitForm) :
    evalBitForm W (xs ++ ys) = (evalBitForm W xs ^^ evalBitForm W ys) := by
  unfold evalBitForm
  rw [← Array.foldl_toList, ← Array.foldl_toList, ← Array.foldl_toList, Array.toList_append]
  rw [List.foldl_append]
  suffices ∀ (l : List BitRef) (b : Bool),
      l.foldl (fun acc ref => acc ^^ W.bit ref.word ref.bit) b =
        (b ^^ l.foldl (fun acc ref => acc ^^ W.bit ref.word ref.bit) false) by
    rw [this ys.toList]
  intro l
  induction l with
  | nil => intro b; simp
  | cons r rs ih =>
    intro b
    simp only [List.foldl_cons, Bool.false_xor]
    rw [ih (b ^^ W.bit r.word r.bit), ih (W.bit r.word r.bit), Bool.xor_assoc]

instance (I : Instance) (pub : Witness I.publicWords) (W : Witness I.numWords) :
    Decidable (I.PublicHolds pub W) := by
  unfold Instance.PublicHolds; infer_instance

instance (I : Instance) (pub : Witness I.publicWords) (W : Witness I.numWords) :
    Decidable (I.Satisfies pub W) := by
  unfold Instance.Satisfies; infer_instance

def Instance.check (I : Instance) (pub : Witness I.publicWords) (W : Witness I.numWords) : Bool :=
  decide (I.Satisfies pub W)

theorem Instance.check_iff (I : Instance) (pub : Witness I.publicWords) (W : Witness I.numWords) :
    I.check pub W = true ↔ I.Satisfies pub W :=
  decide_eq_true_iff

/-! ## Chip-Local Satisfaction from Global `ChipCircuit.Satisfies` -/

def ChipBody.evalLocal (body : ChipBody) (s : Side) (pins : Nat → Bool) (eqIdx : Nat) : Bool :=
  ((body.csr s).pins eqIdx).foldl (fun acc p => acc ^^ pins p) false

def ChipBody.LocalHolds (body : ChipBody) (pins : Nat → Bool) : Prop :=
  ∀ e : Fin (64 * body.packets),
    (body.evalLocal .a pins e.val && body.evalLocal .b pins e.val) = body.evalLocal .c pins e.val

def ChipGroup.pinVal {n : Nat} (g : ChipGroup) (W : Witness n) (i p : Nat) : Bool :=
  let ref := g.pinRef i p
  W.bit ref.word ref.bit

theorem evalBitForm_map_pinRef {n : Nat} (g : ChipGroup) (W : Witness n) (i : Nat) (ps : Array Nat) :
    evalBitForm W (ps.map (g.pinRef i)) = ps.foldl (fun acc p => acc ^^ g.pinVal W i p) false := by
  unfold evalBitForm ChipGroup.pinVal
  rw [← Array.foldl_toList, ← Array.foldl_toList, Array.toList_map]
  suffices ∀ (l : List Nat) (b : Bool),
      (l.map (g.pinRef i)).foldl (fun acc ref => acc ^^ W.bit ref.word ref.bit) b =
        l.foldl (fun acc p => acc ^^ W.bit (g.pinRef i p).word (g.pinRef i p).bit) b from
    this ps.toList false
  intro l
  induction l with
  | nil => intro b; rfl
  | cons p ps ih => intro b; exact ih _

/-- If group `g` is the sole contributor on its packet range `[packetBase .. packetBase + invocations * body.packets)`,
then global `C.Satisfies pub W` implies `g.body.LocalHolds` on every invocation `i < g.invocations`. -/
theorem ChipCircuit.localHolds_of_satisfies (C : ChipCircuit)
    {pub : Witness C.publicWords} {W : Witness C.numWords}
    (hSat : C.Satisfies pub W)
    (g : ChipGroup)
    (hInBounds : g.packetBase + g.invocations * g.body.packets ≤ C.numPackets)
    (hSole : ∀ (r : Fin C.numPackets) (k : Fin 64),
      g.packetBase ≤ r.val → r.val < g.packetBase + g.invocations * g.body.packets →
      evalBitForm W (C.toInstance.a r k) = evalBitForm W (g.laneForm .a r.val k) ∧
      evalBitForm W (C.toInstance.b r k) = evalBitForm W (g.laneForm .b r.val k) ∧
      evalBitForm W (C.toInstance.c r k) = evalBitForm W (g.laneForm .c r.val k))
    {i : Nat} (hi : i < g.invocations) :
    g.body.LocalHolds (g.pinVal W i) := by
  intro ⟨e, he⟩
  have hPos : 0 < g.body.packets := Nat.two_pow_pos g.body.packetLog
  let pkt := e / 64
  let k : Fin 64 := ⟨e % 64, Nat.mod_lt _ (by decide)⟩
  have hpkt : pkt < g.body.packets := by omega
  let rNat := g.packetBase + i * g.body.packets + pkt
  have hrLt : rNat < C.numPackets := by
    have : (i + 1) * g.body.packets ≤ g.invocations * g.body.packets :=
      Nat.mul_le_mul_right _ (by omega)
    have : i * g.body.packets + pkt < (i + 1) * g.body.packets := by
      rw [Nat.add_mul, Nat.one_mul]; omega
    dsimp [rNat]; omega
  let r : Fin C.numPackets := ⟨rNat, hrLt⟩
  have hPktEq := congrArg (fun v : Word => v.getLsbD k.val) (hSat.2.1 r)
  rw [BitVec.getLsbD_and] at hPktEq
  change (BitVec.getLsbD (evalPacketRow W (C.toInstance.a r)) k.val &&
          BitVec.getLsbD (evalPacketRow W (C.toInstance.b r)) k.val) =
          BitVec.getLsbD (evalPacketRow W (C.toInstance.c r)) k.val at hPktEq
  rw [evalPacketRow_getLsbD, evalPacketRow_getLsbD, evalPacketRow_getLsbD] at hPktEq
  obtain ⟨hA, hB, hC⟩ := hSole r k (by dsimp [r, rNat]; omega) (by
    have : (i + 1) * g.body.packets ≤ g.invocations * g.body.packets :=
      Nat.mul_le_mul_right _ (by omega)
    have : i * g.body.packets + pkt < (i + 1) * g.body.packets := by
      rw [Nat.add_mul, Nat.one_mul]; omega
    dsimp [r, rNat]; omega)
  rw [hA, hB, hC] at hPktEq
  have hsub : rNat - g.packetBase = pkt + g.body.packets * i := by
    dsimp [rNat]; rw [Nat.mul_comm i g.body.packets]; omega
  have hdiv : (rNat - g.packetBase) / g.body.packets = i := by
    rw [hsub, Nat.add_mul_div_left _ _ hPos, Nat.div_eq_of_lt hpkt, Nat.zero_add]
  have hmod : (rNat - g.packetBase) % g.body.packets = pkt := by
    rw [hsub, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hpkt]
  have hidx : 64 * pkt + k.val = e := by dsimp [pkt, k]; omega
  have hSide : ∀ s : Side,
      evalBitForm W (g.laneForm s rNat k) = g.body.evalLocal s (g.pinVal W i) e := by
    intro s
    have hcond : ¬(rNat < g.packetBase) := by dsimp [rNat]; omega
    simp only [ChipGroup.laneForm, hcond, ↓reduceIte, hdiv, hmod, hi, hidx]
    exact evalBitForm_map_pinRef g W i _
  rw [hSide .a, hSide .b, hSide .c] at hPktEq
  exact hPktEq

end Ironwood.R1CS
