import Proofs.Hash.Sinsemilla.Positional.Ports

/-! Relate each circuit's ten-bit input slice to the chunking algorithm
used by the independent Recovery Sinsemilla specification. -/
namespace Ironwood.R1CS.Circuit.JoinSplit.PositionalPorts

private abbrev Loop (α : Type) := List α → Array α → Array (List α) → List (List α)

private structure Chunking {α : Type} (go : Loop α) : Prop where
  nil : ∀ acc done, go [] acc done = (done.push acc.toList).toList
  cons : ∀ x xs acc done, go (x::xs) acc done =
    if acc.size == 10 then go xs ((Array.mkEmpty 10).push x) (done.push acc.toList)
    else go xs (acc.push x) done

private theorem mapLoop {α β : Type} (f : α → β) {left : Loop β} {right : Loop α}
    (hl : Chunking left) (hr : Chunking right) (xs : List α) (acc : Array α) (done : Array (List α)) :
    left (xs.map f) (acc.map f) (done.map (List.map f)) = (right xs acc done).map (List.map f) := by
  induction xs generalizing acc done with
  | nil => simp [hl.nil,hr.nil]
  | cons x xs ih =>
    simp only [List.map_cons,hl.cons,hr.cons,Array.size_map]
    split
    · simpa only [Array.mkEmpty_eq,Array.map_push,Array.map_empty,Array.toList_map] using
        ih ((Array.mkEmpty 10).push x) (done.push acc.toList)
    · simpa only [Array.map_push] using ih (acc.push x) done

private theorem mapStart {α β : Type} (f : α → β) {left : Loop β} {right : Loop α}
    (hl : Chunking left) (hr : Chunking right) (x : α) (xs : List α) :
    left (xs.map f) #[f x] #[] = (right xs #[x] #[]).map (List.map f) := by
  simpa only [Array.map_singleton,Array.map_empty] using mapLoop f hl hr xs #[x] #[]

private theorem mapChunks {α β : Type} (f : α → β) (xs : List α) :
    (xs.map f).toChunks 10 = (xs.toChunks 10).map (List.map f) := by
  cases xs with
  | nil => rfl
  | cons x xs =>
    simp only [List.map_cons,List.toChunks]
    apply mapStart f (x := x) (xs := xs) <;> constructor <;> intros <;> rfl

private def slices (width count : Nat) := (List.range count).map fun j =>
  ((List.range width).drop (10*j)).take 10

set_option maxRecDepth 12000 in
private theorem keySlices : (List.range 510).toChunks 10 = slices 510 51 := by decide

set_option maxRecDepth 12000 in
private theorem noteSlices : (List.range 1086).toChunks 10 = slices 1086 109 := by decide

/-- In both applications every chunk read by the statement is the slice
used by the corresponding packed lookup, in the same order. -/
theorem messageChunks (m : Message) (w : Nat → Bool) :
    (m.bits w).toChunks 10 = (List.range m.count).map fun j =>
      (((m.bits w).drop (10*j)).take 10) := by
  have idx : (List.range m.width).toChunks 10 = slices m.width m.count := by
    cases m with
    | keys => exact keySlices
    | note => exact noteSlices
  simp only [Message.bits,mapChunks,idx,slices,List.map_map,Function.comp_def,List.map_take,List.map_drop]

end Ironwood.R1CS.Circuit.JoinSplit.PositionalPorts
