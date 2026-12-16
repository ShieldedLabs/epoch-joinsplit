import Rust.FieldTrial
noncomputable section
namespace Ironwood.Verifier.Rust.FieldTrial
open Aeneas Aeneas.Std Result ControlFlow WP
open epoch_joinsplit.transcript.cursor epoch_joinsplit.field.gf128
open Ironwood.Boundary.FieldStream Ironwood.Verifier.Rust.Positions Ironwood.Commitment
open Ironwood.Boundary
set_option maxHeartbeats 1400000
set_option maxRecDepth 5000

variable (f : Channel.Table) (b : FieldStream.Block)

theorem supplied (m : ℕ) : HasBatch (oracle f b) List.range (stream f b m) := by
  intro i hi
  rw [oracle_eq]
  apply (WP.spec_ok _).mpr
  refine ⟨?_,List.range_succ.symm⟩
  have same : BitVec.ofNat 64 i.val = i.bv := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (show i.val < 2^64 from i.bv.isLt)]
    rfl
  simp only [stream,key,same]
  exact encoded _

variable {C : Type} (src : Source C) (state : ℕ → C)

def collect (bits : U32) (k : Usize) : Result (Option (CV × List F128) × C) := do
  let (v,cs) ← Cursor.field_trial src.raw make bits k src.input (state 0) ()
  ok (v.map (fun p => (p.1,p.2.val)),cs)

def sample := collect (oracle f b) List.range

theorem dispatch (bits : U32) (k : Usize) :
    collect src state bits k = (do
      let (start,s) ← Cursor.start src.raw bits src.input (state 0)
      match start with
      | none => ok (none,s)
      | some (cv,c) =>
        let (xs,_,calls) ← Cursor.read_fields src.raw make c k src.input s ()
        ok (some (cv,xs.val),calls)) := by
  unfold collect Cursor.field_trial
  rw [Std.bind_assoc]
  congr 1
  funext p
  rcases p with ⟨_|⟨cv,c⟩,s⟩
  · simp
  · simp [Std.bind_assoc]
    congr 1
    funext x
    rcases x with ⟨v,c',s'⟩
    simp

def observed (o : Option (CV × List F128)) := o.map fun p => (digest p.1,p.2)

def count (w : Bool) (k : ℕ) := 1 + (k*2+7-front w)/8

theorem calls {m : ℕ} {w : Bool} {z : Batch m} {k : ℕ} {c : Cursor}
    (h : Offset w z (k*2) c) (p : 0 < c.pos.val) :
    c.next_counter.val = count w k := by
  obtain ⟨j,_,hc,le,e⟩ := h
  have size : front w ≤ 4 := by cases w <;> decide
  unfold count
  omega

theorem collect_eq (bits : U32) (le : bits.val ≤ 64) (k : Usize)
    {m : ℕ} (z : Batch m) (valid : HasBatch src state z) (small : m+1 < 2^64)
    (fit : k.val*2 ≤ front (decide (bits > 0#u32)) + m*8) :
    let w := decide (bits > 0#u32)
    collect src state bits k ⦃ o =>
      if (Query.eight (z 0) 7).val < 2^(64-bits.val) then
        observed o.1 = some ((z 0).1,List.ofFn (output w z k fit)) ∧ o.2 = state (count w k.val)
      else o = (none,state 1) ⦄ := by
  intro w
  rw [dispatch]
  apply WP.spec_bind (startBatch _ _ z valid bits le)
  rintro ⟨_|⟨cv,c⟩,s⟩ ⟨cs,pass⟩
  · change ¬ (Query.eight (z 0) 7).val < 2^(64-bits.val) at pass
    dsimp only at cs
    rw [cs]
    simp only [ite_eq_right pass]
    exact (WP.spec_ok _).mpr rfl
  · obtain ⟨ok,h,start,pos⟩ := pass
    have one : c.next_counter.val = 1 := by
      have h := calls (k := 0) start pos
      have bound : front w ≤ 4 := by cases w <;> decide
      change c.next_counter.val = count w 0 at h
      unfold count at h
      omega
    have first : s = state c.next_counter.val := by rw [one]; exact cs
    subst s
    apply WP.spec_bind (vector w z k fit _ _ valid small c start pos)
    rintro ⟨xs,cur,trace⟩ ⟨eq,offset,positive,last⟩
    apply (WP.spec_ok _).mpr
    rw [ite_eq_left ok]
    exact ⟨congrArg some (Prod.ext (cv_eq h) eq),last.trans (congrArg state (calls offset positive))⟩

theorem sample_eq (bits : U32) (le : bits.val ≤ 64) (k : Usize)
    (m : ℕ) (small : m+1 < 2^64)
    (fit : k.val*2 ≤ front (decide (bits > 0#u32)) + m*8) :
    let z := stream f b m
    let w := decide (bits > 0#u32)
    sample f b bits k ⦃ o =>
      if (Query.eight (z 0) 7).val < 2^(64-bits.val) then
        observed o.1 = some ((z 0).1,List.ofFn (output w z k fit)) ∧ o.2 = List.range (count w k.val)
      else o = (none,[0]) ⦄ :=
  collect_eq _ _ bits le k _ (supplied f b m) small fit

def interpret {k : ℕ} {A : Type} (e : (Fin k → F128) ≃ A) (o : Option (CV × List F128)) :=
  (observed o).map fun p => (p.1,e fun i => p.2[i.val]?.getD 0)

theorem interpret_eq {k : ℕ} {A : Type} (e : (Fin k → F128) ≃ A)
    {o : Option (CV × List F128)} {d : Security.Digest} {v : Fin k → F128}
    (eq : observed o = some (d,List.ofFn v)) : interpret e o = some (d,e v) := by
  unfold interpret
  rw [eq,Option.map_some]
  have back : (fun i : Fin k => (List.ofFn v)[i.val]?.getD 0) = v := by
    funext i
    simp
  rw [back]

theorem entry :
    let z := stream f b 10
    sample f b 0#u32 40#usize ⦃ o =>
      interpret Entry.pins o.1 = some ((z 0).1,(Entry.entrySplit z).2.1) ∧
      o.2 = List.range 11 ⦄ := by
  intro z
  apply WP.spec_mono (sample_eq f b 0#u32 (by decide) 40#usize 10 (by decide) (by decide))
  intro o h
  rw [show 64 - (0#u32).val = 64 by rfl] at h
  rw [ite_eq_left (show (Query.eight (z 0) 7).val < 2^64 from (Query.eight (z 0) 7).isLt)] at h
  exact ⟨interpret_eq Entry.pins h.1,h.2⟩

theorem initial :
    let z := stream f b 4
    sample f b 5#u32 14#usize ⦃ o =>
      if (Query.eight (z 0) 7).val < 2^59 then
        interpret Entry.high o.1 = some ((z 0).1,(Entry.innerSplit z).2.2.1) ∧
        o.2 = List.range 5
      else o = (none,[0]) ⦄ := by
  intro z
  apply WP.spec_mono (sample_eq f b 5#u32 (by decide) 14#usize 4 (by decide) (by decide))
  intro o h
  rw [show 64 - (5#u32).val = 59 by rfl] at h
  split at h
  · rename_i good
    rw [ite_eq_left good]
    exact ⟨interpret_eq Entry.high h.1,h.2⟩
  · rename_i bad
    rw [ite_eq_right bad]
    exact h

end Ironwood.Verifier.Rust.FieldTrial
