import Review.Proof.Column
import Review.Proof.Merkle

noncomputable section
namespace Review.Stage
open Ironwood Outer Drift Binary Binary.View
open scoped Classical
set_option maxHeartbeats 600000
variable {U : Type} {l : U → Commitment.History} {g : Bank U}
    {s : Schedule} (c : RS.Code s F) (w : U → s.Word F) (p : U → Path F s.shape.depth 0)
    (t : U → Table F s.shape.m 0)

def lane (x : U) (i : s.Position) (j : Bits s.shape.depth) := Tree.view (fun v => v j) (w x i)
def keep (x : U) := (s.view c.encode (w x)).support (p x) (t x)

private theorem member_iff (x : U) (i : s.Position) :
    (Tree.view (fun _ => 1) (w x i) = 1 ∧
     (p x).apply (lane w x i) Fin.elim0 = c.encode (t x Fin.elim0) i) ↔ i ∈ keep c w p t x := by
  unfold keep support lane
  rw [Finset.mem_filter]
  simp only [Finset.mem_univ,true_and,matchesAt,
    Schedule.view,Tree.view]
  cases w x i with
  | none => simp
  | some a =>
    simp only [Option.map_some,Option.getD_some,true_and,Option.some.injEq]
    exact ⟨fun h => funext fun j => by rw [Subsingleton.elim j (Fin.elim0 : Bits 0)]; exact h,
      fun h => congrFun h Fin.elim0⟩

def answer (x : U) :=
  Drift.Coding.Decode.batch (s := s.shape) (s.view c.encode (w x)) c.read (p x) (t x)

def masked (j : Bits s.shape.depth) (x : U) (i : s.Position) :=
  if i ∈ keep c w p t x then lane w x i j else 0

private theorem atLane (x : U) (j : Bits s.shape.depth) :
    c.read (keep c w p t x) (masked c w p t j x) = answer c w p t x j := by
  apply congrArg (c.read (keep c w p t x))
  funext i
  unfold masked
  split <;> simp_all only [keep,lane,Tree.view,Schedule.view,↓reduceIte]; rfl

def price (s : Schedule) :=
  let k := 2^s.shape.m
  let b := 2^s.shape.depth
  s.positions * (b * 20000) + (k * s.positions +
    (s.positions * (20000+3+4*b) + b * (s.positions + Solver.columnPrice s.positions k)))

theorem run (bound : 2^s.shape.m + s.positions < 2^32)
    (read : ∀ i f, (f = (fun _ : Cube s.shape.depth F => (1 : F)) ∨ ∃ j, f = fun v => v j) →
      Cost l g (fun x => Tree.view f (w x i)) 20000)
    (path : Cost l g p 0) (table : ∀ j, Cost l g (fun x => t x Fin.elim0 j) 0) :
    Cost l g (answer c w p t) (price s) := by
  have count (n : ℕ) : Fintype.card (Bits n) = 2^n := by simp [Bits]
  have size : Fintype.card s.Position = s.positions := Fintype.card_fin _
  have lanes : Cost l g (lane w) (s.positions*(2^s.shape.depth*20000)) := by
    rw [← size,← count]
    exact .tab fun i => .tab fun j => read i _ (.inr ⟨j,rfl⟩)
  refine lanes.use ?_
  intro g₁ i₁ data
  have child : Cost l g₁ (fun x => t x Fin.elim0) 0 :=
    Cost.gather (fun j => (table j).more i₁) (by simp)
  have code := Cost.linear c.encode child
  rw [zero_add,count,size] at code
  refine code.use ?_
  intro g₂ i₂ wanted
  have mask : Cost l g₂ (fun x i => i ∈ keep c w p t x)
      (s.positions * (20000+3+4*2^s.shape.depth)) := by
    rw [← size]
    refine Cost.tab fun i => ?_
    have active := ((read i _ (.inl rfl)).more (i₁.trans i₂)).eq (.fixed 1)
    have folded := (path.more (i₁.trans i₂)).fold ((data.atIdx i).more i₂)
    exact ((active.and (folded.eq (wanted.atIdx i))).pad (by omega)).rewrite fun x =>
      propext (member_iff c w p t x i)
  refine mask.use ?_
  intro g₃ i₃ selected
  rw [← count s.shape.depth]
  refine Cost.tab fun j => ?_
  have values := fun i => (((data.atIdx i).atIdx j).more (i₂.trans i₃))
  have gated : Cost l g₃ (masked c w p t j) s.positions := by
    rw [← size,← Nat.mul_one (Fintype.card s.Position)]
    exact .tab fun i => (selected.atIdx i).choose (values i) (.fixed 0) .field
  refine gated.use ?_
  intro g₄ i₄ y
  exact (Solver.read c (keep c w p t) (masked c w p t j) bound
    (fun i => (selected.atIdx i).more i₄) (fun i => y.atIdx i)).rewrite fun x => atLane c w p t x j

end Review.Stage
