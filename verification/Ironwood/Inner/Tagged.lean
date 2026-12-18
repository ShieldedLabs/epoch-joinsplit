module
public import Ironwood.Inner.Attempts
public import Ironwood.Inner.Concrete
public import Ironwood.Inner.Certified

@[expose] public section
noncomputable section
namespace Ironwood.Inner
open Drift Binary BinaryR1CS
open scoped Classical

namespace Attempts
variable {Q X Y M U V : Type} {O : Q → Type} (s : Schedule Q)
  (o : ∀ k, Answer s O k) (tries : Q → List Label)

theorem search_ok (q : Q) (ls : List Label) (l : Label) (u : O q)
    (h : run o (search s O q ls) = some (l,u)) :
    legal s q l = true ∧ decode (o (q,l)) = some u := by
  induction ls with
  | nil => cases h
  | cons j js ih =>
    rw [search] at h
    split at h
    · rename_i good
      rw [run] at h
      cases e : decode (o (q,j)) with
      | none => rw [e] at h; exact ih h
      | some v =>
        simp only [e,run,Option.some.injEq,Prod.mk.injEq] at h
        obtain ⟨rfl,rfl⟩ := h
        exact ⟨good,e⟩
    · exact ih h

variable [∀ q, Nonempty (O q)]

def chosen (q : Q) : O q :=
  ((run o (search s O q (tries q))).map Prod.snd).getD (Classical.arbitrary _)

/-- Availability depends only on the offered nonces and replies at this key. -/
def available (q : Q) (ls : List Label) :=
  ∃ l ∈ ls, legal s q l = true ∧ ∃ u, decode (o (q,l)) = some u

omit [∀ q, Nonempty (O q)] in
theorem search_none (q : Q) (ls : List Label) :
    run o (search s O q ls) = none ↔ ¬ available s o q ls := by
  induction ls with
  | nil => simp [search,run,available]
  | cons l ls ih =>
    have split : available s o q (l::ls) ↔
        (legal s q l = true ∧ ∃ u, decode (o (q,l)) = some u) ∨ available s o q ls := by
      simp [available,or_and_right,exists_or]
    rw [split,search]
    by_cases g : legal s q l = true
    · rw [ite_eq_left g,run]
      cases e : decode (o (q,l)) <;> simp [g,run,ih]
    · simp [g,ih]

/-- Only visited queries need a successful candidate. After the first
failure the condition is false independently of any default reply. -/
def covered : Algo O X → Prop
  | .done _ => True
  | .query q next => available s o q (tries q) ∧ covered (next (chosen s o tries q))

theorem grind_none (p : Algo O X) :
    run o (grind s tries p) = none ↔ ¬ covered s o tries p := by
  induction p with
  | done x => simp [grind,run,covered]
  | query q next ih =>
    rw [grind,run_bind,covered]
    cases e : run o (search s O q (tries q)) with
    | none => simp [run,(search_none s o q _).mp e]
    | some a =>
      obtain ⟨l,u⟩ := a
      have ok : available s o q (tries q) := by
        by_contra h
        rw [(search_none s o q _).mpr h] at e
        contradiction
      have c : chosen s o tries q = u := by simp [chosen,e]
      simp [run_bind,run,ok,c,ih]

theorem grind_ok (p : Algo O X) (ls : List Label) (x : X)
    (h : run o (grind s tries p) = some (ls,x)) :
    run (chosen s o tries) p = x ∧ run o (check s p ls) = some x := by
  induction p generalizing ls with
  | done y =>
    simp [grind,run] at h
    obtain ⟨rfl,rfl⟩ := h
    exact ⟨rfl,rfl⟩
  | query q next ih =>
    rw [grind,run_bind] at h
    cases e : run o (search s O q (tries q)) with
    | none => simp [e,run] at h
    | some a =>
      obtain ⟨l,u⟩ := a
      simp only [e,run_bind,run,Option.map_eq_some_iff] at h
      obtain ⟨⟨js,y⟩,g,eq⟩ := h
      cases eq
      obtain ⟨ok,hit⟩ := search_ok s o q _ l u e
      have c : chosen s o tries q = u := by simp [chosen,e]
      obtain ⟨path,ver⟩ := ih u js g
      rw [run,c,check,ite_eq_left ok,run,hit]
      exact ⟨path,ver⟩

variable {P : X → U → Prop} {T : Y → V → Prop}
  (a : Reduction (O := O) (.input P U) (.input T V) M) (back : V → U)

def enough (x : X) (w : U) :=
  covered s o tries (a.prove x w) ∧
  covered s o tries (a.reduce x (run (chosen s o tries) (a.prove x w)).1)

theorem abort_iff (x : X) (w : U) :
    run o ((protocol s a back tries).prove x w) = (none,none) ↔ ¬ enough s o tries a x w := by
  simp only [protocol,run_bind,enough]
  cases h : run o (grind s tries (a.prove x w)) with
  | none => simp [run,(grind_none s o tries _).mp h]
  | some p =>
    obtain ⟨ls,m,v⟩ := p
    have ok : covered s o tries (a.prove x w) := by
      by_contra f
      rw [(grind_none s o tries _).mpr f] at h
      contradiction
    simp only [ok,true_and,(grind_ok s o tries _ ls _ h).1,run_bind,← grind_none]
    cases run o (grind s tries (a.reduce x m)) <;> simp [run]

theorem honest (correct : Correct (chosen s o tries) a)
    (x : X) (w : U) (ok : P x w) :
    let r := protocol s a back tries
    let mv := run o (r.prove x w)
    mv = (none,none) ∨ ∃ m ls y v, mv = (some (m,ls),some v) ∧
      run o (r.reduce x (some (m,ls))) = some y ∧ T y v := by
  simp only [protocol,run_bind]
  cases h : run o (grind s tries (a.prove x w)) with
  | none => exact .inl rfl
  | some p =>
    obtain ⟨ls,m,v⟩ := p
    simp only [run_bind]
    cases g : run o (grind s tries (a.reduce x m)) with
    | none => exact .inl rfl
    | some t =>
      obtain ⟨js,y⟩ := t
      have hp := (grind_ok s o tries _ ls _ h).1
      obtain ⟨hr,hv⟩ := grind_ok s o tries _ js _ g
      refine .inr ⟨m,js,y,v,rfl,hv,?_⟩
      have hc := correct x w ok
      simpa only [hp,hr] using hc
end Attempts

structure Work where
  init : ℕ
  skip : ℕ
  sumcheck : ℕ
  mix : ℕ
  frob : ℕ

def target128 : Work := ⟨4,8,6,4,4⟩

variable {H D : Type} {N s t : ℕ} (pow : Work)

def schedule : Attempts.Schedule (Query H GF128 D N s t) where
  bits
    | .prior (.later (.inr (.inl _))) => pow.init
    | .prior (.skip _) => pow.skip
    | .step .. => pow.sumcheck
    | .prior (.mix ..) => pow.mix
    | .prior (.later (.inl _)) => pow.frob
    | _ => 0
  excluded
    | .prior (.skip _) => 64
    | .step .. => 1
    | _ => 0

variable (I : Instance H (N*128) (7+s) t) (fixed : H → Bits (N*128)) (later : D → Type)
  (tries : Query H GF128 D N s t → List Attempts.Label)

abbrev Raw (k : Query H GF128 D N s t × Attempts.Label) :=
  Attempts.Answer (schedule pow) (Answer gf128Grid.nodes later) k

abbrev tagged := Attempts.protocol (schedule pow) (inner I fixed later)
  (Frobenius.unpack gf128TraceBasis) tries

variable [∀ q, Nonempty (later q)]

theorem tagged_complete (o : ∀ k, Raw pow later k) (h : H) (w : Bits (N*128))
    (ok : statement I fixed h w) :
    let R := tagged pow I fixed later tries
    let mv := run o (R.prove h w)
    mv = (none,none) ∨ ∃ m ls y v, mv = (some (m,ls),some v) ∧
      run o (R.reduce h (some (m,ls))) = some y ∧
      Frobenius.output gf128TraceBasis fixed (publicHolds I) y v :=
  Attempts.honest (schedule pow) o tries (inner I fixed later) (Frobenius.unpack gf128TraceBasis)
    (inner_complete I fixed later _) h w ok

theorem tagged_complete_of_available (o : ∀ k, Raw pow later k) (h : H) (w : Bits (N*128))
    (ok : statement I fixed h w)
    (hits : Attempts.enough (schedule pow) o tries (inner I fixed later) h w) :
    let R := tagged pow I fixed later tries
    ∃ m ls y v, run o (R.prove h w) = (some (m,ls),some v) ∧
      run o (R.reduce h (some (m,ls))) = some y ∧
      Frobenius.output gf128TraceBasis fixed (publicHolds I) y v := by
  apply (tagged_complete pow I fixed later tries o h w ok).resolve_left
  exact fun fail => (Attempts.abort_iff (schedule pow) o tries (inner I fixed later)
    (Frobenius.unpack gf128TraceBasis) h w).mp fail hits

variable [∀ q, Fintype (later q)]

def price (k : Query H GF128 D N s t × Attempts.Label) :=
  Attempts.rate (schedule pow) (Answer gf128Grid.nodes later) (rate gf128Grid.nodes later) k

/-- Keep the individual charges available when a caller reads the
same public trial under a different pad interpretation. -/
theorem tagged_losses :
    ∃ d : Loss (Raw (H := H) (N := N) (s := s) (t := t) pow later) (price pow later),
      ∀ l, Covers (tagged pow I fixed later tries) l (d.account.value l) :=
  Attempts.losses (schedule pow) (inner I fixed later) (Frobenius.unpack gf128TraceBasis)
    tries _ (certified gf128FriendlyPrefix I fixed gf128Grid.nodes later gf128TraceBasis)

theorem tagged_sound : Sound (tagged pow I fixed later tries) (Log.weightedCount (price pow later)) :=
  Attempts.sound (schedule pow) (inner I fixed later) (Frobenius.unpack gf128TraceBasis)
    tries _ (certified gf128FriendlyPrefix I fixed gf128Grid.nodes later gf128TraceBasis)

/-- A failed nonce or a rejected point produces none, which has no witness.
The continuation must preserve this rejection. -/
theorem tagged_knowledge {Y V M : Type} {accept : Y → Prop}
    (tail : Reduction (O := Raw (H := H) (N := N) (s := s) (t := t) pow later)
      (.input (Attempts.lifted (Frobenius.output gf128TraceBasis fixed (publicHolds I)))
        (Option (Frobenius.Words GF128 N))) (.output accept V) M)
    (cost : Log (Raw (H := H) (N := N) (s := s) (t := t) pow later) → ℝ)
    (hs : Sound tail cost) :
    KnowledgeSound (statement I fixed) ((tagged pow I fixed later tries).compose tail).verify
      (fun l h m => ((tagged pow I fixed later tries).compose tail).extract l h m ())
      (fun l => Log.weightedCount (price pow later) l + cost l) := by
  apply ((tagged_sound pow I fixed later tries).compose hs).knowledge
  exact fun _ _ _ w ext valid => ⟨w,ext,valid⟩

end Ironwood.Inner
