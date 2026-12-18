import Boundary.Compression.TaggedGame

/-! Interpret the packet and Frobenius loops on the same raw oracle.
Loop indices count down, while messages and nonce arrays advance. -/
noncomputable section
namespace Ironwood.Boundary.Simulator.Flow.Tagged
open Drift Security FieldStream Ironwood.Inner Speculation
open Ironwood.Composition (InnerTape)
open Sequence (Msg)
open scoped Classical
set_option maxHeartbeats 850000
set_option maxRecDepth 5500

abbrev Values := ℕ → GF128
abbrev Then := Digest → Values → Game Bool
abbrev Nonces := ℕ → UInt16

def step (ys : Values) (j : ℕ) (y : GF128) : {x : GF128 // Sumcheck.eqWeight y x ≠ 0} :=
  if h : ys j ≠ 1 + y then ⟨ys j,(SC.filter ..).mpr h⟩
  else ⟨y,(SC.filter ..).mpr (by simp)⟩

def sc (ns : Nonces) : (n : ℕ) → Digest → Msg n → (Fin n → GF128) → Then → Game Bool
  | 0,cv,_,_,k => k cv (fun _ => 0)
  | n+1,cv,msg,y,k =>
    game (.step n) cv (Entry.fields [msg.1.1,msg.1.2]) (ns n) fun d r =>
      if r (0 : Fin 1) ≠ 1 + y 0 then
        sc ns n d msg.2 (Fin.tail y) fun out ys => k out (Function.update ys n (r (0 : Fin 1)))
      else .done false

def fb (ns : Nonces) : (n : ℕ) → Digest → Messages GF128 n → Then → Game Bool
  | 0,cv,_,k => k cv (fun _ => 0)
  | n+1,cv,msg,k =>
    game (.frob n) cv (Entry.fields [msg.1]) (ns n) fun d r =>
      fb ns n d msg.2 fun out ys => k out (Function.update ys n (r (0 : Fin 1)))

attribute [local irreducible] game

variable {q n : ℕ} {k : Then} (ns : Nonces) (cv : Digest)
theorem sc_cost (msg : Msg n) (y : Fin n → GF128) (bound : ∀ d zs, (k d zs).within q) :
    (sc ns n cv msg y k).within (n+q) := by
  induction n generalizing cv k with
  | zero => rw [Nat.zero_add]; exact bound _ _
  | succ n ih =>
    rw [sc,show n+1+q = 0+(0+1+(n+q)) by omega]
    refine within _ _ _ _ _ (a := 0) (q := n+q) (by simp [fields_len]) ?_
    intro d r
    split
    · exact ih d _ _ (fun _ _ => bound _ _)
    · trivial

theorem fb_cost (msg : Messages GF128 n) (bound : ∀ d zs, (k d zs).within q) :
    (fb ns n cv msg k).within (n+q) := by
  induction n generalizing cv k with
  | zero => rw [Nat.zero_add]; exact bound _ _
  | succ n ih =>
    rw [fb,show n+1+q = 0+(0+1+(n+q)) by omega]
    refine within _ _ _ _ _ (a := 0) (q := n+q) (by simp [fields_len]) ?_
    intro d r
    exact ih d _ (fun _ _ => bound _ _)

variable {g : Context} {m : RawLog} {ns cv}

def After (g : Context) (k : Then) (d : Digest) (ys : Values) :=
  ∃ p, Sampling.Consistent g.table p ∧ Drift.Table.play g.table (Raw.program (k d ys)) p = (g.raw,true)

def Extend (n : ℕ) (pre bs : ℕ → Block) := ∀ j, n ≤ j → bs j = pre j

theorem sc_run {msg : Msg n} {y : Fin n → GF128}
    (ok : Sampling.Consistent g.table m)
    (run : Drift.Table.play g.table (Raw.program (sc ns n cv msg y k)) m = (g.raw,true))
    (pre : ℕ → Block) :
    ∃ bs ys, Extend n pre bs ∧ After g k (tail g.table bs n cv) ys ∧
      ∀ t : InnerTape, (∀ j, j < n → t.step j = step ys j) → StepReads g t bs n cv msg y := by
  induction n generalizing cv m k pre with
  | zero => exact ⟨pre,fun _ => 0,fun _ _ => rfl,⟨m,ok,run⟩,fun _ _ => trivial⟩
  | succ n ih =>
    rw [sc] at run
    let b := block (.step n) ⟨cv,Entry.fields [msg.1.1,msg.1.2],[]⟩ (ns n)
    obtain ⟨paid,rest⟩ := short (g := g) (by simp [fields_len]) ok run
    dsimp only at rest
    split at rest
    · rename_i pass
      obtain ⟨bs,ys,ext,after,reads⟩ := ih (Channel.consistent _ ok _) rest (Function.update pre n b)
      let x := ((Stage.step n).coins g.table b).2 (0 : Fin 1)
      have here : bs n = b := (ext n le_rfl).trans (Function.update_self ..)
      refine ⟨bs,Function.update ys n x,fun j hj =>
        (ext j (by omega)).trans (Function.update_of_ne (by omega : j ≠ n) ..),?_,?_⟩
      · rw [tail,here]
        exact after
      intro t eq
      rw [StepReads,here]
      refine ⟨rfl,pair_tagged ..,?_,reads t ?_⟩
      · have same : (t.step n (y 0)).val = x := by
          rw [eq n (by omega),step,dite_eq_left (by rw [Function.update_self]; exact pass)]
          exact Function.update_self ..
        rw [same]
        have single : (fun _ : Fin 1 => x) = ((Stage.step n).coins g.table b).2 :=
          funext fun j => by fin_cases j; rfl
        erw [single]
        exact paid
      · intro j hj
        rw [eq j (by omega)]
        unfold step
        simp only [Function.update_of_ne (by omega : j ≠ n)]
    · cases (show false = true from congrArg Prod.snd rest)

theorem fb_run {msg : Messages GF128 n}
    (ok : Sampling.Consistent g.table m)
    (run : Drift.Table.play g.table (Raw.program (fb ns n cv msg k)) m = (g.raw,true))
    (pre : ℕ → Block) :
    ∃ bs ys, Extend n pre bs ∧ After g k (tail g.table bs n cv) ys ∧
      ∀ t : InnerTape, (∀ j, j < n → t.frob j = ys j) → SwitchReads g t bs n cv msg := by
  induction n generalizing cv m k pre with
  | zero => exact ⟨pre,fun _ => 0,fun _ _ => rfl,⟨m,ok,run⟩,fun _ _ => trivial⟩
  | succ n ih =>
    rw [fb] at run
    let b := block (.frob n) ⟨cv,Entry.fields [msg.1],[]⟩ (ns n)
    obtain ⟨paid,rest⟩ := short (g := g) (by simp [fields_len]) ok run
    dsimp only at rest
    obtain ⟨bs,ys,ext,after,reads⟩ := ih (Channel.consistent _ ok _) rest (Function.update pre n b)
    let x := ((Stage.frob n).coins g.table b).2 (0 : Fin 1)
    have here : bs n = b := (ext n le_rfl).trans (Function.update_self ..)
    refine ⟨bs,Function.update ys n x,fun j hj =>
      (ext j (by omega)).trans (Function.update_of_ne (by omega : j ≠ n) ..),?_,?_⟩
    · rw [tail,here]
      exact after
    intro t eq
    rw [SwitchReads,here]
    refine ⟨rfl,?_,?_,reads t ?_⟩
    · change Verifier.Recovery.value (Channel.tagged (Entry.fields [msg.1]) _).1.1 = _
      rw [Bridge.tag_one]
      simp [Verifier.Recovery.value,Bridge.last]
    · rw [eq n (by omega),Function.update_self]
      have single : (fun _ : Fin 1 => x) = ((Stage.frob n).coins g.table b).2 :=
        funext fun j => by fin_cases j; rfl
      erw [single]
      exact paid
    · intro j hj
      rw [eq j (by omega),Function.update_of_ne (by omega : j ≠ n)]

end Ironwood.Boundary.Simulator.Flow.Tagged
