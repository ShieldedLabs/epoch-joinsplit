import Boundary.Fit
import Review.Load

/-! The certificate returns one key, sender and verifier. All guarantees
refer to that system. The simulator has no access to the witness, observer
state or continuation when it draws a proof and an oracle table. -/
noncomputable section
namespace Review
open Drift Ironwood Boundary Finset Prefix
open FiatShamir.Blake3 (Digest)
open scoped Privacy.Bridge Classical BigOperators
set_option synthInstance.maxSize 5000
set_option maxRecDepth 6500

structure System {Q : Type} (O : Q → Type) (P : Type) where
  key : Key
  placement : Placement.Checked
  send : Placement.Checked → Security.Public → Flat →
    Privacy.Bridge.Seeds → Privacy.RS.Masks → Digest → Algo O (Option P)
  verify : Composition.Layout → Verifier O P

/-- Read the same four binary matrices as the verifier. -/
def Key.Satisfies (k : Key) (x : Security.Public) (w : Flat) :=
  (∀ j : Fin (Composition.N*128), j.val < 26*64 → w j = publicBits x j) ∧
  (∀ i j, (Ironwood.BinaryR1CS.parity w (k.a i j) && Ironwood.BinaryR1CS.parity w (k.b i j)) = Ironwood.BinaryR1CS.parity w (k.c i j)) ∧
  ∀ i j, Ironwood.BinaryR1CS.parity w (k.copy i j) = false

/-- Keep the public prefix and the private pairs assigned a slot. -/
def kept (p : Placement.Checked) (w : Flat) : Flat :=
  fun j => if j.val < 13*128 ∨ p.entry (j.val/128) < Composition.N then w j else false

section
variable {Q P : Type} {O : Q → Type} [DecidableEq Q] [∀ i, Fintype (O i)] [∀ i, Nonempty (O i)]
variable (sys : System O P)

def System.failure (p : Placement.Checked) (x : Security.Public) (w : Flat) :=
  𝔼 r, 𝔼 m, 𝔼 d, (sys.send p x w r m d).expect [] fun l out =>
    -- Refusal counts as failure. A released proof uses the sender's oracle log.
    out.elim 1 fun proof => (sys.verify p.layout x proof).expect l fun _ z => if z.isSome then 0 else 1

def System.real (p : Placement.Checked) (x : Security.Public) (w : Flat)
    (h : Drift.Log O) (after : Digest → Option P → Algo O Bool) :=
  𝔼 r, 𝔼 m, 𝔼 d, (sys.send p x w r m d).expect h fun l out => yes l (after d out)

/-- The loader fixes the answer family O, the proof type P and the projection
of the shared log onto its compression entries. No party chooses these. -/
structure System.Secure (sys : System O P) (raw : Drift.Log O → Commitment.History) : Prop where
  knowledge : ∀ layout, Knowledge raw (sys.verify layout)
  sound : ∀ x w, sys.key.Satisfies x w → ∃ t, Security.Opens x t
  complete : ∀ x t, Security.Opens x t → ∃ w, sys.key.Satisfies x (kept sys.placement w)
  acceptance : ∀ p x w, sys.key.Satisfies x (kept p w) → sys.failure p x w ≤ 9216 / 100000
  zeroKnowledge : ∃ sim : Placement.Checked → Security.Public → (h : Drift.Log O) → Digest → Rank.Sampler P h,
    ∀ {A : Type} (start : Algo O A) (place : A → Placement.Checked)
      (input : A → Security.Public) (wit : A → Flat) (observe : A → Digest → Option P → Algo O Bool),
      (∀ a, sys.key.Satisfies (input a) (kept (place a) (wit a))) →
      ∀ q, Reference.maxCalls start + q ≤ 2^63 →
      (∀ a d out, Reference.maxCalls (observe a d out) ≤ q) →
      |start.expect [] (fun h a => sys.real (place a) (input a) (wit a) h (observe a)) -
       start.expect [] (fun h a => 𝔼 d, (sim (place a) (input a) h d).run d (observe a))| ≤
        3561 / 2^128

/-- A valid opening suffices for a fresh, guarded attempt on the
returned placement. Refusal and verifier rejection both count. -/
theorem System.Secure.honest {raw} (h : sys.Secure raw) {x t} (ok : Security.Opens x t) :
    ∃ w, sys.key.Satisfies x (kept sys.placement w) ∧
      sys.failure sys.placement x w ≤ 9216 / 100000 := by
  obtain ⟨w,sat⟩ := h.complete x t ok
  exact ⟨w,sat,h.acceptance _ _ _ sat⟩

end

set_option maxHeartbeats 400000
attribute [local irreducible] Finset.expect Review.prove Review.check
variable {C : R1CS.ChipCircuit} (dims : Dimensions C)

def recovery (defaultPlacement : Placement.Checked) : System Online.Oracle Reference.Proof where
  key := key dims
  placement := defaultPlacement
  send p x w r m d :=
    (prove dims p x (Boundary.words dims w) r m d).run.bind fun out => .done (Rank.release out)
  verify := verify (key dims)

variable (p : Placement.Checked) (x : Security.Public) (w : Flat)

open Composition Inner in
theorem satisfies_iff (width : C.publicWords = 26) :
    (key dims).Satisfies x w ↔
      C.Satisfies (R1CS.Circuit.JoinSplit.Public.packFor width x) (Boundary.words dims w) := by
  let v := Frobenius.pack gf128TraceBasis w
  have bits_eq : bits v = w := Frobenius.unpack_pack gf128TraceBasis w
  constructor
  · rintro ⟨pub,gates,copies⟩
    have ok : Solves (binary dims x) v := by
      rw [solves_iff,bits_eq]
      refine ⟨⟨?_,?_⟩,gates,copies⟩
      · exact (pub ⟨0, by decide⟩ (by decide)).trans (by simp [publicBits])
      · intro j hj
        change j.val ≤ 26*64-1 at hj
        exact (pub j (by omega)).trans (congrFun (publicBits_eq x) j)
    have h := Boundary.satisfies dims width x v ok
    rwa [bits_eq] at h
  intro sat
  have eq : unpackWords (Boundary.words dims w) = w := by
    funext j
    have bound : j.val/64 < C.numWords := by
      have : j.val < 2^20 * 128 := j.isLt
      rw [dims.words]
      omega
    simp only [unpackWords,R1CS.Witness.bit,dite_eq_left bound,Boundary.words]
    rw [R1CS.getLsbD_pack64 _ ⟨j.val%64,by omega⟩]
    congr 1
    exact Fin.ext (by dsimp; omega)
  have h := statement_of_satisfies dims width x _ sat
  rw [eq] at h
  refine ⟨?_,h.2⟩
  intro j hj
  rw [publicBits_eq]
  exact h.1.2.2 j (show j.val ≤ 26*64-1 by omega)

theorem kept_words :
    Boundary.words dims (kept p w) = Placement.trim p.data (Boundary.words dims w) := by
  funext i
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  simp only [Placement.trim,Boundary.words]
  rw [R1CS.getLsbD_pack64 _ ⟨j,hj⟩]
  have bound : i.val < 2^21 := dims.words ▸ i.isLt
  have live : (64*i.val+j < 13*128 ∨ p.entry ((64*i.val+j)/128) < Composition.N) ↔
      Placement.live p.data i.val := by
    simp only [Placement.live,Placement.pairs,Composition.N,Placement.Checked.entry,
      Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,show (64*i.val+j)/128=i.val/2 by omega]
    omega
  rw [kept,if_congr live rfl rfl]
  split
  · rw [R1CS.getLsbD_pack64 _ ⟨j,hj⟩]
  · simp

variable (cert : Certified C)

theorem retained_iff :
    (key cert.dimensions).Satisfies x (kept p w) ↔
      p.Satisfies C.toInstance cert.certificate.publicSize x (Boundary.words cert.dimensions w) := by
  rw [satisfies_iff _ _ _ cert.certificate.publicSize,kept_words]
  rfl

/-- Existing packed callers use the same sender on exactly the same values. -/
theorem recovery_packed (v : R1CS.Witness C.numWords) (covers : Placement.covers p.data C)
    (sat : C.Satisfies (R1CS.Circuit.JoinSplit.Public.packFor cert.certificate.publicSize x) v) :
    (recovery cert.dimensions p).key.Satisfies x (kept p (unpackWords v)) ∧
    ∀ r m d, (recovery cert.dimensions p).send p x (unpackWords v) r m d =
      (prove cert.dimensions p x v r m d).run.bind fun out => .done (Rank.release out) := by
  constructor
  · apply (retained_iff p x _ cert).mpr
    rw [words_unpack]
    exact p.of_cover cert x v covers sat
  · simp [recovery,words_unpack]

theorem recovery_failure (base : Placement.Checked) :
    (recovery dims base).failure p x w = Rank.failure x p dims (Boundary.words dims w) := by
  simp only [System.failure,recovery,Rank.failure,Bind.bind,Check.bind,Check.need,Algo.expect_bind]
  iterate 3 apply expect_congr rfl; intro _ _
  apply congrArg
  funext l out
  cases out with
  | none => rfl
  | some proof =>
    simp only [Algo.expect,Algo.bind]
    cases Rank.release (some proof) <;> rfl

theorem recovery_real (base : Placement.Checked) (h : Online.Log) (after : Follow) :
    (recovery dims base).real p x w h after = Rank.executed x p (Rank.guarded after) dims (Boundary.words dims w) h := by
  simp only [System.real,recovery,Algo.expect_bind,Rank.executed,Rank.guarded]
  rfl

/-- The same placement works for all openings. Clearing omitted pairs
preserves all four matrices of the verifier key. -/
theorem opening_satisfies (covers : Placement.covers p.data C) {t} (ok : Security.Opens x t) :
    ∃ v, (key cert.dimensions).Satisfies x (kept p v) := by
  obtain ⟨s,rfl,valid⟩ := ok
  obtain ⟨v,sat,_⟩ := Recovery.openingComplete cert.certificate valid
  exact ⟨unpackWords v,(recovery_packed p s.encode cert v covers sat).1⟩

theorem recovery_secure (cert : Certified C) (covers : Placement.covers p.data C) :
    (recovery cert.dimensions p).Secure Online.raw where
  knowledge := sound cert
  sound x w ok := by
    have sat := (satisfies_iff cert.dimensions x w cert.certificate.publicSize).mp ok
    obtain ⟨s,t,_,enc,rules⟩ := Recovery.sound cert.certificate x _ sat
    exact ⟨t,s,enc,rules⟩
  complete x _ := opening_satisfies p x cert covers
  acceptance p x w ok := by
    rw [recovery_failure]
    exact Rank.acceptance x p _ cert ((retained_iff p x w cert).mp ok)
  zeroKnowledge := by
    let parent : Privacy.Trees.Parent := fun a _ => a
    refine ⟨fun p x h d => Rank.sampler x p cert.dimensions h parent d,?_⟩
    intro A start place input wit observe valid q budget cap
    simp only [recovery_real,← Rank.simulate_eq]
    exact Rank.adaptiveInputs parent cert start place input (fun a => Boundary.words cert.dimensions (wit a))
      observe (fun a => (retained_iff _ _ _ cert).mp (valid a)) q budget cap

/-- The algorithm audit adds just the equality with the high-level verifier. -/
def loadVerifier : IO {sys : System Online.Oracle Reference.Proof //
    sys.Secure Online.raw ∧ sys.verify = verify sys.key} := do
  let ⟨layout, cert⟩ ← checkedDimensions
  let some ⟨p, covers⟩ := Placement.fit? layout.circuit
    | throw (IO.userError "no checked covering placement for the Recovery circuit")
  return ⟨recovery cert.dimensions p,recovery_secure p cert covers,rfl⟩

/-- Keep the same checked pair and all its security guarantees. -/
def loadSystem : IO {sys : System Online.Oracle Reference.Proof // sys.Secure Online.raw} := do
  let s ← loadVerifier
  return ⟨s.val,s.property.1⟩

end Review
