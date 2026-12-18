module
public import Ironwood.Composition.Requests
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Tactic.NormNum

/-! Read a masked history at a fixed pad. The projected log need not
be clean. We transport the per-entry losses, so only the public log
has to obey the fresh-query rule. -/
@[expose] public section
noncomputable section
namespace Ironwood.Composition
open Drift Ironwood.Inner BinaryR1CS
open Drift.Binary (Functional)
open scoped Classical

def read (p : Pads) (e : Entry Draw) : Entry Trial :=
  ⟨e.input.clear p,e.input.read p e.output⟩

-- The loss bound holds at every possible pad, even for unrelated
-- speculative keys. The public request needs no fee certificate.
def rate (_ : Masked) : ℝ := 1 / 2^128

private theorem trial (i : Request) : fee i ≤ 1 / 2^128 := by
  rw [fee,price_eq]
  rcases i.1 with e|⟨j,k⟩
  · cases e with
    | later a =>
      rcases a with a|h|u
      · simp only [Inner.cost]; split <;> norm_num [work,Inner.target128]
      · norm_num [Inner.cost,work,Inner.target128]
      · contradiction
    | packet _ | mix _ _ | skip _ => norm_num [Inner.cost,work,Inner.target128]
  · simp only [Inner.cost]; split <;> norm_num [work,Inner.target128]

def transport (p : Pads) (d : Loss Trial fee) : Loss Draw rate where
  value e := d.value (read p e)
  nonneg _ := d.nonneg _
  mean i := by
    exact (Fintype.expect_equiv (i.read p) _ _ (fun _ => rfl)).trans_le ((d.mean _).trans (trial _))

abbrev bits (w : Packed) := Frobenius.unpack gf128TraceBasis w
abbrev fixed (w : Packed) (_ : Unit) := bits w
-- Only the prover searches. Verification consumes the submitted labels.
abbrev tries (_ : Query Unit GF128 Empty N 10 4) : List Attempts.Label := []
abbrev check (I : Circuit) (w : Packed) := tagged work I (fixed w) closed tries

def output (z : Plan) (p : Pads) : Functional Unit GF128 N :=
  ⟨(),z.coeff,score gf128Grid z.coins (z.cipher.unmask p)⟩

/-- Public ideal specification. The same ciphertext, coefficients and
challenge sequence must describe the replay under every pad interpretation.
The verifier reduction does not inspect the analysis opening. -/
def Replays (I : Circuit) (l : Log Draw) (z : Plan) (labels : List Attempts.Label) :=
  ∃ path : Log Draw, path.Sublist l ∧ ∀ p : Pads,
    ((check I 0).reduce () (some ((z.cipher.unmask p).wire,labels))).replay
      (path.map (read p)) = some (some (output z p))

/-- Unrelated speculative queries cannot shadow the chosen replay when
different masked histories yield the same clear request. -/
theorem Replays.weaken {I : Circuit} {l h : Log Draw} {z labels}
    (r : Replays I l z labels) (more : l.Sublist h) : Replays I h z labels := by
  obtain ⟨path,sub,run⟩ := r
  exact ⟨path,sub.trans more,run⟩

def Solves (I : Circuit) (w : Packed) := satisfies I (fixed w) () w

/-- Eliminate the internal opening map from the conclusion. -/
theorem solves_iff (I : Circuit) (w : Packed) :
    Solves I w ↔
      publicHolds I () (bits w) ∧
      (∀ i j, (parity (bits w) (I.a i j) && parity (bits w) (I.b i j)) =
        parity (bits w) (I.c i j)) ∧
      (∀ i j, parity (bits w) (I.copy i j) = false) := by
  simp only [Solves,satisfies,statement,BinaryR1CS.bound,fixed,bits,true_and]

variable (I : Circuit) (w : Packed)

theorem trial_losses :
    ∃ d : Loss Trial fee, ∀ l, Covers (check I w) l (d.account.value l) :=
  tagged_losses work I (fixed w) closed tries

def innerAccount (p : Pads) := (transport p (trial_losses I w).choose).account

theorem circuit {l : Log Draw} {z : Plan} {labels} (p : Pads)
    (run : Replays I l z labels) (pub : publicHolds I () (bits w))
    (dot : ∑ i, z.coeff i * w i = (output z p).value)
    (small : (innerAccount I w p).value l < 1) : Solves I w := by
  obtain ⟨path,sub,replays⟩ := run
  have replay := replays p
  unfold check at replay
  rw [tagged_public I (fixed 0) closed work tries (fixed w)] at replay
  have h := (trial_losses I w).choose_spec (path.map (read p)) _ _ _ replay (some w)
  have out : Attempts.lifted (Frobenius.output gf128TraceBasis (fixed w) (publicHolds I))
      (some (output z p)) w :=
    ⟨_,rfl,⟨(Frobenius.pack_unpack gf128TraceBasis w).symm,pub⟩,dot⟩
  by_contra bad
  have miss : ¬∃ v, some (Frobenius.unpack gf128TraceBasis w) = some v ∧ statement I (fixed w) () v := by
    rintro ⟨_,e,ok⟩
    cases e
    exact bad ok
  simp only [Boundary.input] at h
  rw [ite_eq_left ⟨w,rfl,out⟩,ite_eq_right (by exact miss),sub_zero] at h
  let d := transport p (trial_losses I w).choose
  have le : d.account.value path ≤ d.account.value l :=
    (sub.map d.value).sum_le_sum (d.nonnegSum l)
  apply (lt_of_le_of_lt le small).not_ge
  simpa only [d,transport,Loss.account,List.map_map,Function.comp_def] using h

end Ironwood.Composition
