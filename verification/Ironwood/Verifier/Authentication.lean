module
public import Drift.Merkle.Proofs.Frontier
public import Ironwood.Commitment.Opening
import Mathlib.Tactic.Ring

/-! Interpret a successful bottom-up multiproof as a single sparse Drift
tree. Query labels keep the original sample order independent of wire order. -/
@[expose] public section
noncomputable section
namespace Ironwood.Verifier.Authentication
open Drift.Frontier
open Drift Binary Folding FiatShamir.Blake3 Ironwood.Commitment Ironwood.Outer Projection

variable {J A : Type} (fmt : Layout A) (l : History) (pos : J → ℕ) (value : J → A)
  (hash : Digest → Digest → Digest)

/-- A node covers a set of query labels. Its index is relative to its
height, whereas the hash and opening algorithms take absolute positions. -/
private def Represents (h : ℕ) (node : Node Digest) (P : J → Prop) : Prop :=
  let base := node.1 * 2^h
  ∃ t : Proof J h, ((t.map value).hash fmt base).replay l = some node.2 ∧
    ∀ j, P j → base ≤ pos j ∧ pos j < base + 2^h ∧ t.opening base (pos j) = some j

/-- Split the labels between the head tree and the remaining forest. No
query can disappear when a pair is replaced by its parent. -/
private def Forest (h : ℕ) : List (Node Digest) → (J → Prop) → Prop
  | [], P => ∀ j, ¬P j
  | x::xs, P => ∃ Q R, Represents fmt l pos value h x Q ∧
      Forest h xs R ∧ ∀ j, P j → Q j ∨ R j

def Recorded (p : Pair Digest) : Prop :=
  (compress (fmt.iv, (p.2.1,p.2.2), 0, 64, 4)).replay l = some (hash p.2.1 p.2.2)

private theorem hidden (h i : ℕ) (d : Digest) :
    Represents fmt l pos value h (i,d) (fun _ => False) :=
  ⟨.hidden d,by simp [Proof.map,Proof.hash,Algo.replay],by simp⟩

private theorem branch {h i : ℕ} {a b : Digest} {P Q : J → Prop}
    (left : Represents fmt l pos value h (2*i,a) P)
    (right : Represents fmt l pos value h (2*i+1,b) Q)
    (record : Recorded fmt l hash (i,a,b)) :
    Represents fmt l pos value (h+1) (merge hash (i,a,b)) (fun j => P j ∨ Q j) := by
  have lo : 2*i * 2^h = i * 2^(h+1) := by ring
  have hi : (2*i+1) * 2^h = i * 2^(h+1) + 2^h := by ring
  simp only [Represents,merge,lo,hi] at left right ⊢
  obtain ⟨t,ht,ot⟩ := left
  obtain ⟨u,hu,ou⟩ := right
  refine ⟨.branch t u, ?_, ?_⟩
  · simp only [Proof.map,Proof.hash,Algo.replay_bind,ht,hu,Option.bind_some]
    exact record
  · have width : 2^(h+1) = 2^h + 2^h := by ring
    intro j hj
    rw [Proof.opening]
    rcases hj with hj|hj
    · obtain ⟨a,b,c⟩ := ot j hj
      exact ⟨a,by omega,by simp [b,c]⟩
    · obtain ⟨a,b,c⟩ := ou j hj
      exact ⟨by omega,by omega,by simp [not_lt.mpr a,c]⟩

private theorem promote {h : ℕ} {xs : List (Node Digest)} {ss : List Digest}
    {P : J → Prop} {ps : List (Pair Digest)} {tail : List Digest}
    (forest : Forest fmt l pos value h xs P)
    (pass : layer xs ss = some (ps,tail))
    (records : ∀ p ∈ ps, Recorded fmt l hash p) :
    Forest fmt l pos value (h+1) (ps.map (merge hash)) P := by
  induction xs, ss using layer.induct generalizing P ps with
  | case1 =>
    rw [layer.eq_def] at pass
    simp at pass
    rw [pass.1]
    exact forest
  | case2 i a rest ss hp ih =>
    cases rest with
    | nil => simp [paired] at hp
    | cons x xs =>
      obtain ⟨j,b⟩ := x
      rw [layer.eq_def] at pass
      simp only [hp,↓reduceDIte,List.head_cons,List.tail_cons,emit,
        Option.map_eq_some_iff,Prod.exists,Prod.mk.injEq] at pass
      simp [paired] at hp
      obtain ⟨ev,rfl⟩ := hp
      obtain ⟨qs,_,run,rfl,rfl⟩ := pass
      obtain ⟨Q,R,left,rest,cover⟩ := forest
      obtain ⟨S,T,right,rest,more⟩ := rest
      have e : 2*(i/2) = i := by omega
      refine ⟨_,T,branch fmt l pos value hash (i := i/2) (a := a) (b := b)
        (by rw [e]; exact left) (by rw [e]; exact right) (records _ (.head _)),
        ih rest run (fun p mem => records p (.tail _ mem)),?_⟩
      intro j hj
      rcases cover j hj with hq|hr
      · exact .inl (.inl hq)
      · exact (more j hr).imp_left Or.inr
  | case3 i a rest hp =>
    rw [layer.eq_def] at pass
    simp [hp] at pass
  | case4 i a xs hp d ds ih =>
    rw [layer.eq_def] at pass
    simp only [hp,↓reduceDIte,emit,Option.map_eq_some_iff,Prod.exists,Prod.mk.injEq] at pass
    obtain ⟨qs,_,run,rfl,rfl⟩ := pass
    obtain ⟨Q,R,node,rest,cover⟩ := forest
    have tailOk := ih rest run (fun p mem => records p (.tail _ mem))
    have recd := records _ (.head _)
    split <;> rename_i parity
    · have e : 2*(i/2) = i := by omega
      rw [ite_eq_left parity] at recd
      exact ⟨_,R,branch fmt l pos value hash (i := i/2) (a := a)
        (by rw [e]; exact node) (hidden ..) recd,tailOk,fun j hj => (cover j hj).imp_left Or.inl⟩
    · have e : 2*(i/2)+1 = i := by omega
      rw [ite_eq_right parity] at recd
      exact ⟨_,R,branch fmt l pos value hash (i := i/2) (b := a)
        (hidden ..) (by rw [e]; exact node) recd,tailOk,fun j hj => (cover j hj).imp_left Or.inr⟩

/-- Only parent calls reached on a successful run must be in the history. -/
def Logged : ℕ → List (Node Digest) → List Digest → Prop
  | 0, _, _ => True
  | n+1, xs, ss => ∀ ps tail, layer xs ss = some (ps,tail) →
      (∀ p ∈ ps, Recorded fmt l hash p) ∧ Logged n (ps.map (merge hash)) tail

private theorem build {n h : ℕ} {xs : List (Node Digest)} {ss : List Digest}
    {P : J → Prop} {d : Digest}
    (forest : Forest fmt l pos value h xs P)
    (logged : Logged fmt l hash n xs ss)
    (run : root hash n xs ss = some d) :
    Represents fmt l pos value (h+n) (0,d) P := by
  induction n generalizing h xs ss with
  | zero =>
    rw [Drift.Frontier.root.eq_def] at run
    split at run
    · cases run
      obtain ⟨Q,R,node,empty,cover⟩ := forest
      obtain ⟨t,ht,opened⟩ := node
      exact ⟨t,ht,fun j hj => opened j ((cover j hj).resolve_right (empty j))⟩
    all_goals contradiction
  | succ n ih =>
    rw [Drift.Frontier.root.eq_def] at run
    simp only [bind,Option.bind_eq_some_iff,Prod.exists] at run
    obtain ⟨ps,tail,pass,next⟩ := run
    obtain ⟨records,more⟩ := logged ps tail pass
    rw [show h + (n+1) = h+1+n by omega]
    exact ih (promote fmt l pos value hash forest pass records) more next

private theorem start (dig : J → Digest) (js : List J)
    (leaves : ∀ j, (fmt.hash (pos j) (value j)).replay l = some (dig j)) :
    Forest fmt l pos value 0 (js.map fun j => (pos j,dig j)) (fun j => j ∈ js) := by
  induction js with
  | nil => simp [Forest]
  | cons j js ih =>
    refine ⟨fun k => k = j,_,⟨.leaf j,?_,?_⟩,ih,fun k hk => List.mem_cons.mp hk⟩
    · simpa [Proof.map,Proof.hash] using leaves j
    · rintro k rfl
      simp [Proof.opening]

variable {F : Type} [Field F] {s : Schedule}

/-- Produce the actual input to Opening.link or Opening.terminal. -/
theorem opening (layout : Layout (Cube s.shape.depth F)) (d : Digest)
    (path : Path F s.shape.depth 0) (positions : Fin s.queries ↪ s.Position)
    (y : Fin s.queries → F) (sent : Fin s.queries → Sent F s.shape.depth)
    (dig : Fin s.queries → Digest) (order : List (Fin s.queries))
    (ss : List Digest) (complete : ∀ j, j ∈ order) (nz : coefficient path ≠ 0)
    (leaves : ∀ j, (layout.hash (positions j).val (restore path (y j) (sent j))).replay l =
      some (dig j))
    (logged : Logged layout l hash s.logN (order.map fun j => ((positions j).val,dig j)) ss)
    (run : root hash s.logN (order.map fun j => ((positions j).val,dig j)) ss = some d) :
    ∃ o : Opening F s, o.sent = sent ∧ (o.check layout d path positions y).replay l = some True := by
  have init := start layout l (fun j => (positions j).val)
    (fun j => restore path (y j) (sent j)) dig order leaves
  have tree := build _ _ _ _ _ init logged run
  rw [Nat.zero_add] at tree
  obtain ⟨t,ht,opened⟩ := tree
  simp only [zero_mul] at ht opened
  refine ⟨⟨sent,t⟩,rfl,?_⟩
  simp [Opening.check,Algo.replay_bind,ht,Algo.replay,nz,fun j => (opened j (complete j)).2.2]

end Ironwood.Verifier.Authentication
