import Boundary.ProjectGame

/-! Even for an arbitrary fixed table, successful authentication
consumes the full sibling window. This lets the extractor read the
entire disclosure as one contiguous sequence of field words. -/
noncomputable section
namespace Ironwood.Boundary.Simulator.Flow.Project
open DriftLab Security Inner Binary Verifier.Frontier
set_option maxRecDepth 5600
set_option maxHeartbeats 400000

variable (f : Channel.Table) {X I A : Type}

private theorem each_eq (call : I → Game X) (xs : List I) :
    eval f (Tree.each call xs) = xs.map (fun i => eval f (call i)) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [Tree.each,chain,chain,eval,ih,List.map_cons]

private theorem levels_eq (fmt : Commitment.Layout A) (n : ℕ)
    (xs : List (Node Digest)) (ss : List Digest) :
    eval f (Tree.levels fmt n xs ss) = root (Tree.hash fmt f) n xs ss := by
  induction n generalizing xs ss with
  | zero =>
    rw [Tree.levels.eq_def,root.eq_def]
    split <;> try rfl
    · split <;> first | rfl | grind
    · contradiction
  | succ n ih =>
    rw [Tree.levels,chain,each_eq,root,← Tree.plan_eq,Tree.complete]
    cases tail : (Tree.plan xs ss).2 with
    | none => rfl
    | some rest =>
      simp only [Option.map_some,bind,Option.bind_some,ih]
      rfl

theorem batch_size {s : Outer.Schedule} {fmt : Commitment.Layout (Cube s.shape.depth GF128)}
    {path : Binary.Path GF128 s.shape.depth 0} {pos : Fin s.queries ↪ s.Position}
    {y : Fin s.queries → GF128} {sent : Fin s.queries → Commitment.Projection.Sent GF128 s.shape.depth}
    {ss : List Digest} {d : Digest}
    (h : eval f (Tree.batch fmt path pos y sent ss) = some d) :
    ss.length = Opening.siblings pos := by
  rw [Tree.batch] at h
  split at h
  · contradiction
  rw [chain,each_eq,levels_eq] at h
  have len := count_eq _ h
  simp only [List.map_map,Function.comp_def,Tree.node,chain,eval] at len
  exact len

variable {w u v : WireIn} {m n : ℕ}

theorem take_join {x : Fin m → GF128} {y : Fin n → GF128}
    (first : w.take m = some (x,u)) (second : u.take n = some (y,v)) :
    w.take (m+n) = some (Fin.append x y,v) := by
  unfold WireIn.take at first
  split at first <;> try contradiction
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj first).symm
  unfold WireIn.take at second
  dsimp only at second
  split at second <;> try contradiction
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj second).symm
  rw [WireIn.take,dite_eq_left (by omega)]
  refine congrArg some (Prod.ext ?_ ?_)
  · dsimp only
    funext i
    cases i using Fin.addCases with
    | left j => rw [Fin.append_left]; rfl
    | right j =>
      rw [Fin.append_right]
      simp only [Fin.val_natAdd,Nat.mul_add,Nat.add_assoc]
  · simp only [Nat.mul_add,Nat.add_assoc]

theorem past_take {x : Fin m → GF128} (first : w.take m = some (x,u)) :
    u.offset ≤ u.bytes.size := by
  unfold WireIn.take at first
  split at first <;> try contradiction
  obtain ⟨_,rfl⟩ := Prod.mk.inj (Option.some.inj first).symm
  assumption

theorem take_window (valid : w.offset ≤ w.bytes.size) (len : (w.window n).length = n) :
    ∃ y, w.take (2*n) = some (y,w.advance (w.window n)) ∧
      List.ofFn y = (w.window n).flatMap Opening.digestFields := by
  simp only [WireIn.window,List.length_ofFn] at len
  rw [WireIn.take,dite_eq_left (by omega)]
  refine ⟨fun i => Verifier.Recovery.value
    (Verifier.Recovery.fieldAt w.bytes (w.offset+16*i.val) (by omega)),?_,?_⟩
  · simp only [WireIn.advance,WireIn.window,List.length_ofFn,len,
      show 16*(2*n) = 32*n by omega]
  · rw [List.ofFn_mul',WireIn.window,List.flatMap_def,List.map_ofFn,List.ofFn_congr len]
    apply congrArg List.flatten
    apply congrArg List.ofFn
    funext i
    simp only [List.ofFn_succ,List.ofFn_zero,Opening.digestFields,Function.comp_apply,
      Fin.val_cast,Fin.val_succ,Fin.val_zero,Nat.mul_zero,Nat.add_zero,Nat.mul_add,Nat.mul_one,
      ← Nat.mul_assoc,show 16*2 = 32 by rfl,Nat.add_assoc]

end Ironwood.Boundary.Simulator.Flow.Project
