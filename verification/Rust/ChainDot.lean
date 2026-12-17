import Rust.ProbeDot

/-! Between stage boundaries each newly batched probe adds the same
value to both the folded equation and the deferred probe sum. -/
noncomputable section
namespace Ironwood.Verifier.Rust.Fold
open epoch_joinsplit epoch_joinsplit.field.gf128 outer.claim
open DriftLab Folding Binary
set_option maxHeartbeats 900000
variable {s : Shape} {m n k t : ℕ}

private theorem batch_dot (x : State F128 s (n+1)) (v : Table F128 s.m (n+1)) :
    Outer.Equation.dot x.ready.linear v = Outer.Equation.dot x.ordinary.linear v +
      ∑ i, x.weights i * Binary.eval (x.fresh i).point v := by
  change (∑ i, ∑ j, (x.ordinary.linear i j +
    ∑ l, x.weights l * weight (x.fresh l).point i j) * v i j) =
      (∑ i, ∑ j, x.ordinary.linear i j * v i j) + _
  simp only [add_mul,Finset.sum_add_distrib,Finset.sum_mul,Binary.eval,
    Finset.mul_sum,mul_assoc]
  congr 1
  rw [Finset.sum_comm (s := Finset.univ (α := Fin x.count))]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

def current : {n : ℕ} → State F128 s n → Table F128 s.m n
  | 0,x => x.ordinary.linear
  | _+1,x => x.ready.linear

theorem current_start (input : Binary.Sum F128 s.m s.depth)
    (p : Fin s.anchors → Point F128 s.m s.depth) (y : Fin s.anchors → F128) :
    current (Folding.start (s := s) input p y) = input.linear := by
  suffices ∀ {j} (x : State F128 s j), x.count = 0 → current x = x.ordinary.linear from
    this (Folding.start (s := s) input p y) rfl
  intro j x zero
  cases j with
  | zero => rfl
  | succ =>
    funext i j
    have : IsEmpty (Fin x.count) := by rw [zero]; infer_instance
    simp [current,State.ready,Binary.Sum.batch]

def probes (rs : List F128) (a : Cube 7 F128) (d : Deferred) :=
  (d.probes.val.map (Native.probeTerm rs a)).sum

theorem remaining {rs pre : List F128} {r : Fin k → F128}
    (path : rs = pre ++ List.ofFn r) : rs.drop (rs.length-k) = List.ofFn r := by
  rw [path,List.length_append,List.length_ofFn,Nat.add_sub_cancel,List.drop_left]

private theorem updated_dot {off d out v} {x : State F128 s n} {rs : List F128}
    (h : Updated off d out v n x) (r : Fin k → F128) (path : rs = out.folds.val ++ List.ofFn r)
    (a : Cube 7 F128) (dim : n+s.m = k+7) :
    Outer.Equation.dot (current x) (test r a dim) - probes rs a out =
      Outer.Equation.dot x.ordinary.linear (test r a dim) - probes rs a d := by
  cases n with
  | zero => rw [current,probes,probes,h.2.1]
  | succ =>
    obtain ⟨_,_,buf,pack,add⟩ := h
    rw [current,batch_dot,probes,add,List.map_append,List.sum_append]
    have eq := probe_dot r (remaining path) a dim pack x.weights
    change ((buf.val.zip (List.ofFn x.weights)).map _).sum = _ at eq
    rw [eq,probes]
    abel

theorem Chain.dot {off d out} {x : State F128 s n} {z} (h : Chain off out z n x d)
    {rs : List F128} (a : Cube 7 F128) (last : Fin t → F128)
    (path : rs = out.folds.val ++ List.ofFn last) (dim : s.m = t+7) :
    ∃ r : Fin (t+n) → F128, rs = d.folds.val ++ List.ofFn r ∧
      Outer.Equation.dot z.ordinary.linear (test last a (by omega)) - probes rs a out =
        Outer.Equation.dot (current x) (test r a (by omega)) - probes rs a d := by
  induction n generalizing d with
  | zero =>
    obtain ⟨rfl,rfl⟩ := h
    exact ⟨last,path,rfl⟩
  | succ n ih =>
    obtain ⟨y,b,v,c,_,_,_,fold,_,push,_,update,rest⟩ := h
    obtain ⟨r,full,eq⟩ := ih rest
    refine ⟨Fin.cons c r,?_,?_⟩
    · rw [full,push,List.append_assoc,List.ofFn_succ]
      simp
    · rw [eq,updated_dot update r full a _,fold,adjoint,current]

end Ironwood.Verifier.Rust.Fold
