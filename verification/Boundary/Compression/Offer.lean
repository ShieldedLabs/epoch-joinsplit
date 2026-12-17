import Boundary.Compression.Simulator

/-! Compile a split into an ideal query without materializing a counter
group. Locality means each response to the observer needs only its own
residual answer and the stored ideal draw. -/
noncomputable section
namespace Ironwood.Boundary.Simulator
open DriftLab Security FieldStream Speculation
open scoped Classical BigOperators
set_option maxHeartbeats 750000
set_option maxRecDepth 5000

variable {n : ℕ} {A R : Type} (e : Batch n ≃ A × R)

def replace (a : A) (r : Batch n) := e.symm (a,(e r).2)

def Local := ∀ (a : A) (r s : Batch n) (i : Fin (n+1)), r i = s i →
  replace e a r i = replace e a s i

def install (c : Codec) (b : Block) (a : A) : Codec := fun k x =>
  c k (inject e b a (fun _ => x) k)

theorem installed (locality : Local e) (c : Codec) (b : Block) (a : A) (t : Tape) :
    applyTable (install e c b a) t = applyTable c (inject e b a t) := by
  funext k
  apply congrArg (c k)
  unfold inject put
  split
  · rename_i hit
    apply locality
    simp [stream,hit.choose_spec]
  · rfl

theorem untouched (c : Codec) (b : Block) (a : A) (k : Key)
    (miss : ∀ i : Fin (n+1), key b i.val ≠ k) : install e c b a k = c k := by
  funext x
  unfold install inject
  rw [outside _ _ _ _ miss]

def Clear (c : Codec) (b : Block) (n : ℕ) :=
  ∀ i : Fin (n+1), c (key b i.val) = id

theorem reveals (locality : Local e) (limit : n < 2^64) {c : Codec} {b : Block}
    (clear : Clear c b n) (a : A) (t : Tape) :
    e (stream (applyTable (install e c b a) t) b n) =
      (a,(e (stream t b n)).2) := by
  have eq (s : Tape) : stream (applyTable c s) b n = stream s b n := by
    funext i
    simp [stream,applyTable,clear i]
  rw [installed e locality,eq,assigned _ _ limit]

def offer {h : Online.Log} {c : Codec} (q : Request) (ne : q.1 ≠ .raw)
    (fresh : h.lookup q = none) (b : Block) (e : Batch n ≃ Online.Oracle q × R)
    (limit : n < 2^64) (locality : Local e) : Offer h c where
  query := q
  structured := ne
  fresh := fresh
  update := install e c b
  law pay := by
    simp only [installed e locality]
    have eq := exchange e b limit (fun t => pay (applyTable c t))
    refine (Eq.trans ?_ eq).trans ?_
    · apply Finset.expect_congr (by ext; simp)
      intro a _
      apply Finset.expect_congr (by ext; simp)
      intro t _
      rfl
    apply Finset.expect_congr (by ext; simp)
    intro t _
    rfl

end Ironwood.Boundary.Simulator
