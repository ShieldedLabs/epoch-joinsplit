import Privacy.Sender
import Review.Outer.Prove

/-! Compare the two descriptions of an honest fold. The privacy plan
computes a linear form on the original word. The sender batches evaluations
in a state on a progressively smaller table. Keep the exit weights separate
since they come from the link draw, outside the closing fold. -/
noncomputable section
namespace Review.Fields
open Drift Binary Folding Ironwood Outer Inner Privacy.RS Privacy.RS.Concrete Privacy.RS.Query
open scoped Classical BigOperators
set_option synthInstance.maxSize 5000
set_option maxRecDepth 6000
set_option maxHeartbeats 900000

variable {s : Schedule} {n : ℕ}

/-- All public data needed to compute the running linear coefficient. -/
structure Stage (s : Schedule) where
  c : Concrete.Coins s
  t : Concrete.Input s
  r : Query.Rounds s
  q : Running.Form s.shape.m s.shape.depth
  α : F
  mask : Masks
  stage : ∃ p d, AtStage p d c t
  same : c.r = r.r
  installed : ∀ i, c.coeff i = Running.vector (Running.run r c.fresh q (i.val+1) i.isLt) +
    α • atDepth t c.r (i.val+1) i.isLt (scatter mask)

def pack {k : ℕ} (v : Fin k → F) : (n : ℕ) → Weights F n k
  | 0 => ()
  | _+1 => v

variable (a : Stage s)

def Stage.coeff (n : ℕ) (h : n ≤ s.shape.depth) :=
  Running.vector (Running.run a.r a.c.fresh a.q n h) +
    a.α • atDepth a.t a.c.r n h (scatter a.mask)

theorem Stage.top : atDepth a.t a.c.r s.shape.depth le_rfl = a.t := by
  obtain ⟨_,_,h⟩ := a.stage
  generalize a.c = c, a.t = t at *
  cases h <;> rfl

theorem Stage.down (i : Fin s.shape.depth) (w : Composition.Word) :
    atDepth a.t a.c.r i.val i.isLt.le w =
      fold (a.c.r i) (atDepth a.t a.c.r (i.val+1) i.isLt w) := by
  obtain ⟨_,_,h⟩ := a.stage
  exact h.next i w

theorem Stage.step (i : Fin s.shape.depth) :
    a.coeff i.val i.isLt.le = fold (a.c.r i) (a.c.coeff i) +
      ∑ j, a.r.fresh i j • weight (a.c.fresh i j) := by
  have next : Running.run a.r a.c.fresh a.q i.val i.isLt.le =
      Running.advance a.r a.c.fresh i (Running.run a.r a.c.fresh a.q (i.val+1) i.isLt) :=
    Nat.decreasingInduction_succ_left _ _ i.isLt _
  rw [Stage.coeff,next,a.down,a.installed,Running.fold_add,add_right_comm
    (fold _ _) (a.α • _),Running.advance,← a.same]
  congr 1
  funext k l
  simp [Running.vector,LinearMap.sum_apply,Equation.dot,Equation.basisVector,
    ite_and,Finset.sum_apply]

structure Aligned (h : n ≤ s.shape.depth) (x : State F s.shape n) (v : Fin x.count → F) : Prop where
  linear : Wire.linear x
  anchors : ∀ j, (x.anchors j).point = suffixPoint (a.c.anchors j) h
  weights : x.weights = pack v n
  coeff : (x.ordinary.batch x.fresh v).linear = a.coeff n h

theorem beginStage (input : Binary.Sum F s.shape.m s.shape.depth)
    (lin : input.quadratic = 0) (eq : input.linear = Running.vector a.q +
      a.α • a.t (scatter a.mask)) (y : Fin s.shape.anchors → F) :
    Aligned a le_rfl (start input a.c.anchors y) Fin.elim0 := by
  refine ⟨lin,?_,?_,?_⟩
  · intro j
    change a.c.anchors j = _
    simp [suffixPoint]
  · change Weights.empty F s.shape.depth = pack (k := 0) Fin.elim0 s.shape.depth
    cases s.shape.depth <;> rfl
  · funext b j
    simp [start,Binary.Sum.batch,Stage.coeff,a.top,Running.run,Nat.decreasingInduction_self,eq,Finset.sum_of_isEmpty]

variable {a} {h : n + 1 ≤ s.shape.depth} {x : State F s.shape (n+1)} {v : Fin x.count → F}

theorem Aligned.ready (ok : Aligned a h x v) : x.ready.linear = a.c.coeff ⟨n,h⟩ := by
  rw [State.ready,ok.weights,a.installed]
  exact ok.coeff

theorem Aligned.suffix (ok : Aligned a h x v) (j) :
    Binary.suffix (x.anchors j) = suffixPoint (a.c.anchors j) (n := n) (by omega) := by
  rw [Binary.suffix,ok.anchors]
  refine Prod.ext (funext fun i => ?_) rfl
  dsimp [suffixPoint,Fin.tail]
  apply congrArg (a.c.anchors j).1
  exact Fin.ext (by dsimp; omega)

def header {i : Fin s.shape.depth} (u : Step s i) : Wire.Header F s.shape :=
  ⟨u.1.1,u.1.2,u.2.1⟩

theorem Aligned.header (ok : Aligned a h x v) (w : Composition.Word) :
    Wire.header x (atDepth a.t a.c.r (n+1) h w) =
      Fields.header ((disclose a.c a.t w).2.2 ⟨n,h⟩) := by
  let u := atDepth a.t a.c.r (n+1) h w
  let i : Fin s.shape.depth := ⟨n,h⟩
  have z : x.ready.quadratic = 0 := ok.linear
  change Wire.Header.mk (x.ready.message u).atZero (x.ready.message u).constant
      (fun j => slope (x.anchors j) u) =
    Wire.Header.mk (Equation.dot (side false (a.c.coeff i)) (side false u))
      (Equation.dot (side true (a.c.coeff i) - side false (a.c.coeff i))
        (side true u - side false u))
      (fun j => Equation.dot (weight (suffixPoint (a.c.anchors j) i.isLt.le))
        (side true u - side false u))
  rw [Wire.Header.mk.injEq]
  refine ⟨?_,?_,?_⟩
  · simp [Binary.Sum.message,Binary.Sum.value,z,ok.ready,Equation.dot,side,i]
  · simp [Binary.Sum.message,z,ok.ready,Equation.dot,side,i,mul_comm]
  · funext j
    rw [slope,ok.suffix,map_sub]
    rfl

theorem Aligned.advance (ok : Aligned a h x v) (g : Packet F s.shape)
    (e : Folding.Reply F s.shape n) :
    let i : Fin s.shape.depth := ⟨n,h⟩
    Aligned a i.isLt.le (Folding.advance x g (a.c.fresh i) e
      (0,a.c.r i,pack (a.r.fresh i) n)) (a.r.fresh i) := by
  intro i
  refine ⟨Wire.stays_linear x ok.linear _ _ _ _,ok.suffix,rfl,?_⟩
  rw [a.step]
  funext b j
  change fold (a.c.r i) x.ready.linear b j +
    ∑ k, a.r.fresh i k * weight (a.c.fresh i k) b j = _
  simp [ok.ready,Finset.sum_apply,i]

end Review.Fields
