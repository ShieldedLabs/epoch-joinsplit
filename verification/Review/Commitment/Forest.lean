import Review.Commitment.Hiding
import Review.Outer.Commit

/-! All three Recovery commitments use a single compression table.
Use exactly the unopened positions of the public disclosure plan. -/
noncomputable section
namespace Review.Forest
open Drift Binary Ironwood Commitment Inner Privacy.RS Privacy.RS.Concrete
open FiatShamir.Blake3 (Digest Block Answer)
open Review.OuterProof
open scoped Classical BigOperators
set_option maxRecDepth 6000
set_option synthInstance.maxSize 5000
set_option maxHeartbeats 900000

variable {Y : Type} [AddCommGroup Y] [Module F Y] {view : Composition.Word →ₗ[F] Y}
  {d b : ℕ} (s : Stage view d b) (p : Tape Y)

abbrev Hidden := {i : Fin (2^d) // ¬s.opened ((addr d).symm i)}
abbrev Index := Hidden p.first ⊕ Hidden p.middle ⊕ Hidden p.last

private def counter : Index p → BitVec 64
  | .inl i => LaneCodec.first.counter i.val.val
  | .inr (.inl i) => LaneCodec.second.counter i.val.val
  | .inr (.inr i) => LaneCodec.third.counter i.val.val

private theorem different : Function.Injective (counter p) := by
  rintro (a|b|c) (u|v|w) eq <;> apply_fun BitVec.toNat at eq <;>
    simp only [counter,Layout.counter,LaneCodec.first,LaneCodec.second,LaneCodec.third,
      LaneCodec.layout,BitVec.toNat_append_eq_mul_add,BitVec.toNat_ofNat,
      show (0 : BitVec 16).toNat = 0 from rfl,show (1 : BitVec 16).toNat = 1 from rfl,
      show (2 : BitVec 16).toNat = 2 from rfl] at eq
  all_goals simp only [Sum.inl.injEq,Sum.inr.injEq,reduceCtorEq]
  all_goals first | omega | (apply Subtype.ext; apply Fin.ext; omega)

def leaves : Raw.Leaves (Index p) where
  iv := LaneCodec.iv
  counter := counter p
  distinct := different p
  prior
    | .inl _ | .inr (.inl _) => 3
    | .inr (.inr _) => 7

def atPos (x : Composition.Word) (i : Fin (2^d)) := s.encode x ((addr d).symm i)

def data (x : Composition.Word) : (leaves p).Data
  | .inl i => LaneCodec.first.pack (atPos p.first x i.val)
  | .inr (.inl i) => LaneCodec.second.pack (atPos p.middle x i.val)
  | .inr (.inr i) => LaneCodec.third.pack (atPos p.last x i.val)

variable (x : Composition.Word) (v : Secret → Composition.Word)

private theorem moves (move : s.Moves v) (i : Hidden s) :
    Function.Injective fun c => atPos s (x + v c) i.val := by
  intro c a eq
  apply move _ i.property
  simpa only [atPos,map_add,Pi.add_apply,add_right_inj] using eq

theorem distinct (m₁ : p.first.Moves v) (m₂ : p.middle.Moves v) (m₃ : p.last.Moves v)
    (i : Index p) : Function.Injective (fun c => data p (x + v c) i) := by
  rcases i with i|i|i
  · exact LaneCodec.first.pack.injective.comp (moves _ x v m₁ i)
  · exact LaneCodec.second.pack.injective.comp (moves _ x v m₂ i)
  · exact LaneCodec.third.pack.injective.comp (moves _ x v m₃ i)

def contents (j : ℕ) := if h : j < 2^d then atPos s x ⟨j,h⟩ else 0

variable (fmt : Layout (Cube b F))

def realTree :=
  Tree.build LaneCodec.iv (fun j => fmt.hash j (contents s x j)) d 0

def simLeaf (z : Hidden s → Block) (j : ℕ) : Algo Answer Digest :=
  if h : j < 2^d then
    if openAt : s.opened ((addr d).symm ⟨j,h⟩) then fmt.hash j (atPos s x ⟨j,h⟩)
    else .done (z ⟨⟨j,h⟩,openAt⟩).1
  else .done LaneCodec.iv

def simTree (z : Hidden s → Block) :=
  Tree.build LaneCodec.iv (simLeaf s x fmt z) d 0

private theorem build_eq (t : Raw.Oracle) (f g : ℕ → Algo Answer Digest)
    (n j : ℕ) (eq : ∀ k, j ≤ k → k < j + 2^n → Raw.eval t (f k) = Raw.eval t (g k)) :
    Raw.eval t (Tree.build LaneCodec.iv f n j) = Raw.eval t (Tree.build LaneCodec.iv g n j) := by
  induction n generalizing j with
  | zero =>
    simp only [Tree.build,Raw.bind,eq j le_rfl (by simp)]
  | succ n ih =>
    have left := ih j (fun k lo hi => eq k lo (by rw [pow_succ]; omega))
    have right := ih (j + 2^n) (fun k lo hi => eq k (by omega) (by rw [pow_succ]; omega))
    simp only [Tree.build,Raw.bind,left,right]

theorem substitute (t : Raw.Oracle) (z : Hidden s → Block) (y : Composition.Word)
    (same : view y = view x)
    (hidden : ∀ i : Hidden s, Raw.eval t (fmt.hash i.val.val (atPos s y i.val)) = (z i).1) :
    Raw.eval t (realTree s y fmt) = Raw.eval t (simTree s x fmt z) := by
  apply build_eq
  intro k _ hi
  rw [zero_add] at hi
  simp only [contents,simLeaf,dite_eq_left hi]
  split
  · rename_i showAt
    have eq := congrFun (s.visible_eq same) ((addr d).symm ⟨k,hi⟩)
    simp only [Stage.visible,showAt,ite_true] at eq
    unfold atPos
    rw [eq]
  · rename_i hideAt
    exact hidden ⟨⟨k,hi⟩,hideAt⟩

abbrev Observe (Y : Type) := Y → Tree 20 → Tree 18 → Tree 17 → Algo Answer Bool

variable (D : Observe Y)

def real :=
  (realTree p.first x LaneCodec.first).bind fun a =>
  (realTree p.middle x LaneCodec.second).bind fun b =>
  (realTree p.last x LaneCodec.third).bind fun c =>
  D (p.view x) a b c

def simulate (z : Index p → Block) :=
  (simTree p.first x LaneCodec.first (fun i => z (.inl i))).bind fun a =>
  (simTree p.middle x LaneCodec.second (fun i => z (.inr (.inl i)))).bind fun b =>
  (simTree p.last x LaneCodec.third (fun i => z (.inr (.inr i)))).bind fun c =>
  D (p.view x) a b c

theorem coupled (t : Raw.Oracle) (y : Composition.Word) (eq : p.view y = p.view x) :
    Raw.eval t (real p y D) =
      Raw.eval t (simulate p x D (((leaves p).slots (data p y)).read t)) := by
  let z := ((leaves p).slots (data p y)).read t
  have h := (leaves p).digest (data p y) t
  have a := substitute p.first x LaneCodec.first t (fun i => z (.inl i)) y eq
    (fun i => h (.inl i))
  have b := substitute p.middle x LaneCodec.second t (fun i => z (.inr (.inl i))) y eq
    (fun i => h (.inr (.inl i)))
  have c := substitute p.last x LaneCodec.third t (fun i => z (.inr (.inr i))) y eq
    (fun i => h (.inr (.inr i)))
  simp only [real,simulate,Raw.bind,a,b,c,eq]
  rfl

/-- For the public Reed–Solomon code, the entire tree used by the
privacy experiment is the sender's actual commitment algorithm. -/
theorem realCommit {a : Outer.Schedule} (plan : Plan) (c : Coins a) (input : Input a)
    (project : View → Disclosure a)
    (reads : ∀ w, (project (plan.view w)).1 = (disclose c input w).1)
    (fits : a.shape.m ≤ a.logN) (small : a.logN ≤ 64)
    (code : c.code = Outer.RS.Additive.code (s := a) (Outer.RS.domain a small) fits)
    (id : BitVec 16) {n : ℕ} (width : 2^a.shape.depth = n*4) :
    Boundary.scope .raw (realTree (plan.tree c input project reads) x
      (LaneCodec.layout id _ n width)) =
    commit (s := a) id width (encoded a (input x)) := by
  have eq : contents (plan.tree c input project reads) x =
      fun j => if h : j < a.positions then encoded a (input x) ⟨j,h⟩ else 0 := by
    funext j
    unfold contents
    by_cases h : j < 2^a.logN
    · rw [dite_eq_left h,dite_eq_left (show j < a.positions from h)]
      exact (encodedAt fits small c input x code _).symm
    · rw [dite_eq_right h,dite_eq_right (show ¬j < a.positions from h)]
  unfold realTree
  rw [eq]
  rfl

end Review.Forest
