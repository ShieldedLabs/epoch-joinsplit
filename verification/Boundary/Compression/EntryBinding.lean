import Security.Verifier
import Boundary.Compression.Entry
import Mathlib.Tactic.Linarith

/-! The entry root occupies the last 256 bits of the final block.
These positions need protection even for speculative continuation calls. -/
noncomputable section
namespace Ironwood.Boundary.Entry
open Drift FiatShamir.Blake3 Ironwood.Commitment
open scoped Classical BigOperators
set_option maxHeartbeats 900000

def entryDigest (k : Key) : Digest := k.2.1.2

def watch (domain : Digest) (h : History) (k : Key) : Finset Digest :=
  (domain :: entryDigest k :: h.map (fun e => entryDigest e.input)).toFinset

def Miss (domain : Digest) (l : History) :=
  ∃ (h t : History) (e : Drift.Entry Answer),
    l = h ++ [e] ++ t ∧ e.output.1 ∈ watch domain h e.input

variable (domain : Digest)

private theorem snoc (h : History) (e : Drift.Entry Answer) :
    Miss domain (h ++ [e]) ↔ Miss domain h ∨ e.output.1 ∈ watch domain h e.input := by
  constructor
  · rintro ⟨p,t,a,eq,hit⟩
    cases t using List.reverseRecOn with
    | nil =>
      rw [List.append_nil] at eq
      obtain ⟨rfl,he⟩ := List.append_inj eq (by simpa using congrArg List.length eq)
      obtain rfl := List.cons.inj he |>.1
      exact Or.inr hit
    | append_singleton t b =>
      rw [← List.append_assoc] at eq
      exact Or.inl ⟨p,t,a,List.append_inj_left eq (by have := congrArg List.length eq; simp at *; omega),hit⟩
  · rintro (⟨p,t,a,rfl,hit⟩|hit)
    · exact ⟨p,t ++ [e],a,by simp,hit⟩
    · exact ⟨h,[],e,by simp,hit⟩

def price (h : History) := (h.length : ℝ) * (h.length+1) / 2^256

private theorem drift : HasDrift (fun l => if Miss domain l then 1 else 0) price := by
  intro h _ k _
  have size : ((watch domain h k).card : ℝ) ≤ h.length + 2 := by
    have le : (watch domain h k).card ≤ h.length + 2 :=
      List.toFinset_card_le _ |>.trans (by simp)
    exact_mod_cast le
  have localBound : (𝔼 a : Digest × Digest,
      if a.1 ∈ watch domain h k then (1 : ℝ) else 0) ≤
      ((h.length : ℝ)+2)/2^256 := by
    rw [Chain.firstHalf,stateSize,Nat.cast_pow,Nat.cast_ofNat]
    exact div_le_div_of_nonneg_right size (by positivity)
  simp only [price,List.length_append,List.length_singleton,Nat.cast_add,Nat.cast_one,
    Finset.expect_sub_distrib,Fintype.expect_const]
  by_cases bad : Miss domain h
  · simp only [snoc,bad,true_or,ite_true,Fintype.expect_const]
    nlinarith [Nat.cast_nonneg (α := ℝ) h.length]
  · simp only [snoc,bad,false_or,ite_false]
    nlinarith [Nat.cast_nonneg (α := ℝ) h.length,localBound]

theorem root_fixed {h t : History} {e : Drift.Entry Answer}
    (ok : Safe LaneCodec.iv (h ++ [e] ++ t)) (clean : ¬ Miss domain (h ++ [e] ++ t)) :
    Fixed h (h ++ [e] ++ t) (entryDigest e.input) := by
  induction t using List.reverseRecOn with
  | nil =>
    simp only [List.append_nil] at *
    intro a ha eq
    rcases List.mem_append.mp ha with old | now
    · rw [← eq]
      exact ok.split.1.here a old
    · obtain rfl := List.mem_singleton.mp now
      exact (clean ((snoc domain _ _).mpr (.inr (by simp [watch,eq])))).elim
  | append_singleton t b ih =>
    rw [← List.append_assoc] at ok clean ⊢
    intro a ha eq
    rcases List.mem_append.mp ha with old | now
    · exact ih ok.split.1 (fun x => clean ((snoc domain _ _).mpr (.inl x))) a old eq
    · obtain rfl := List.mem_singleton.mp now
      exact (clean ((snoc domain _ _).mpr (.inr (by simp [watch,eq])))).elim

def Bad (l : History) := ¬Safe LaneCodec.iv l ∨ Miss domain l

/-- A single loss allowance for both guards, including abandoned branches.
It leaves one n(n+1)/2^256 unit of the simulation reserve unused. -/
theorem loss {v : Security.Verify} {u : Security.Setup} (limits : Security.VerifierLimits v u)
    {a : Security.Game (Security.Public × Security.Proof)} {q : ℕ} (cap : a.within q) :
    let n : ℝ := q + Security.verifierCalls
    (Raw.run v u a).prob (fun l _ => Bad domain l) ≤ 3*n*(n+1)/2^256 := by
  let p := Raw.run v u a
  have nil : ¬Miss domain [] := by simp [Miss]
  have late := driftBound (drift domain) p
  have zero : price [] = 0 := by simp [price]
  simp only [nil,ite_false,zero,zero_add,sub_zero] at late
  have le : p.prob (fun l _ => Bad domain l) ≤
      p.prob (fun l _ => ¬Safe LaneCodec.iv l) + p.expect [] (fun l _ => if Miss domain l then 1 else 0) := by
    unfold Algo.prob
    rw [← Algo.expect_add]
    apply Algo.expect_mono
    intro l _
    unfold Bad
    by_cases h : Safe LaneCodec.iv l <;> by_cases m : Miss domain l <;> simp [h,m]
  refine le.trans ((add_le_add (failure LaneCodec.iv p) late).trans ?_)
  rw [← Algo.expect_add]
  apply Raw.cost limits cap
  intro l bound
  have hl : (l.length : ℝ) ≤ q + (Security.verifierCalls : ℝ) := by exact_mod_cast bound
  change cost l + price l ≤ _
  rw [show cost l + price l = 3*(l.length : ℝ)*(l.length+1)/2^256 by unfold cost price; ring]
  gcongr

abbrev Values := Fin 2 → Word

def lastBlock (v : Values) (n : BitVec 64) : Block := ((v 0,v 1),(0,n ++ (0 : BitVec 64)))

def prefixBlocks (x : Security.Public) (root : Verifier.Recovery.FirstCommitment) (_ : Values) := Header.blocks x root

def flags (i : ℕ) (_ : Bool) : BitVec 32 := if i = 3 then 24 else 16

def prefixRun (x : Security.Public) (root : Verifier.Recovery.FirstCommitment) (v : Values) :=
  Blocks.hash flags domain 0 4 false (prefixBlocks x root v)

def values (_ : Fin 4 → Block) (last : Block) : Values := fun i =>
  if i.val = 0 then last.1.1 else last.1.2

def atInner (h : History) (k : Key) := do
  let bs ← Blocks.read flags domain 0 h 4 false k.1
  let (x,root) := Header.identify fun i => bs (Fin.castAdd 0 i)
  return (x,root,values bs k.2.1,k.2.1.2.2.extractLsb' 64 64)

private theorem values_roundtrip (x : Security.Public) (root : Verifier.Recovery.FirstCommitment) (v : Values) (n : BitVec 64) :
    values (prefixBlocks x root v) (lastBlock v n) = v := by
  funext i
  fin_cases i <;> rfl

/-- Before *any* counter of the initial inner trial is answered, the full
statement, root, two claimed values and nonce are already determined.
No assumption that the parent continuation counters have been read. -/
theorem before_inner {h t : History} {e : Drift.Entry Answer}
    {x : Security.Public} {root : Verifier.Recovery.FirstCommitment} {v : Values} {nonce : BitVec 64}
    (ok : ¬ Bad domain (h ++ [e] ++ t))
    (run : (prefixRun domain x root v).replay (h ++ [e] ++ t) = some e.input.1)
    (msg : e.input.2.1 = lastBlock v nonce) :
    atInner domain h e.input = some (x,root,v,nonce) := by
  have safe := not_not.mp (not_or.mp ok).1
  have cut : h <+: h ++ [e] ++ t := ⟨[e] ++ t,by simp⟩
  have read := Blocks.recover flags domain 0 safe cut (safe.pin (d := e.input.1) (.inl rfl)) run
  have first : (fun i : Fin 4 => prefixBlocks x root v (Fin.castAdd 0 i)) =
      Header.blocks x root := by funext i; simp [prefixBlocks]
  rw [atInner,read]
  change some (match Header.identify (fun i => prefixBlocks x root v (Fin.castAdd 0 i)) with
    | (x,r) => (x,r,values (prefixBlocks _ _ v) e.input.2.1,e.input.2.1.2.2.extractLsb' 64 64)) = _
  rw [first,Header.identify_blocks,msg,values_roundtrip]
  simp only [lastBlock,BitVec.extractLsb'_append_eq_left]

theorem before_entry {h t : History} {e : Drift.Entry Answer}
    {x : Security.Public} {root : Verifier.Recovery.FirstCommitment}
    (ok : ¬ Bad domain (h ++ [e] ++ t))
    (run : (Header.prefixHash domain x root).replay (h ++ [e] ++ t) = some e.input.1)
    (msg : e.input.2.1 = Header.blocks x root (Fin.last 3)) :
    Header.atKey domain h e.input = some (x,root) ∧ Fixed h (h ++ [e] ++ t) root.digest := by
  have safe := not_not.mp (not_or.mp ok).1
  have eq : entryDigest e.input = root.digest := by rw [entryDigest,msg]; rfl
  exact ⟨Header.at_query safe run msg, eq ▸ root_fixed domain safe (not_or.mp ok).2⟩

end Ironwood.Boundary.Entry
