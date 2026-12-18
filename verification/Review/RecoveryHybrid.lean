import Review.PrefixMove
import Review.RecoveryObserver

/-! Start with the full Recovery experiment, including adaptive choice
of inputs. Center the observation at refusal so that only releases
need a change of variables. The outer commitment still uses the witness. -/
noncomputable section
namespace Review.Prefix
open DriftLab Ironwood Boundary Composition Fields Finset Privacy.RS Privacy.Bridge
open Privacy.RS.Concrete (scatter)
open scoped Classical BigOperators
set_option synthInstance.maxSize 5000
set_option maxRecDepth 6000
set_option maxHeartbeats 500000
attribute [local irreducible] InnerSender.send InnerSender.simulate Batching.send Batching.simulate
attribute [local irreducible] Batching.nonces released Finset.expect
open OuterProof RecoveryObserver
open FiatShamir.Blake3 (Digest)
attribute [local irreducible] Review.prove independent

private theorem differenceOfDraws {A : Type} (p : Algo Online.Oracle A) (l : Online.Log)
    (f g : Online.Log → A → ℝ) :
    independent p l f - independent p l g = independent p l (fun k a => f k a - g k a) := by
  induction p generalizing l with
  | done => simp only [independent]
  | query i next ih =>
    rw [independent,independent,independent]
    split
    · split
      · exact ih _ _
      · simp only [← expect_sub_distrib,ih]
    · simp only [← expect_sub_distrib,ih]

abbrev Follow := Digest → Option Reference.Proof → Algo Online.Oracle Bool


variable {Q : Type} {O : Q → Type} [DecidableEq Q] [∀ i, Fintype (O i)] [∀ i, Nonempty (O i)] in
def yes (l : DriftLab.Log O) (p : Algo O Bool) :=
  p.expect l fun _ b => if b then 1 else 0

def delta (observe : Follow) (d : Digest) (l : Online.Log) (proof : Reference.Proof) :=
  yes l (observe d (some proof)) - yes l (observe d none)

private theorem response (s : Check Online.Oracle Reference.Proof) (h : Online.Log)
    (observe : Follow) (d : Digest) :
    independent s.run h (fun l out => yes l (observe d out)) -
      independent s.run h (fun l _ => yes l (observe d none)) =
      seen s h (delta observe d) := by
  rw [differenceOfDraws,seen]
  apply congrArg
  funext l y
  cases y <;> simp only [sub_self,Option.elim_none,Option.elim_some,delta]

variable {C : R1CS.ChipCircuit} (dims : Dimensions C) {A : Type}
  (before : Algo Online.Oracle A) (placement : A → Placement.Checked) (x : A → Security.Public)
  (w : A → R1CS.Witness C.numWords) (after : A → Follow)

def hybrid :=
  before.expect [] fun h a => 𝔼 m, 𝔼 d,
    let p := placement a
    let I := binary dims (x a)
    yes h (after a d none) + coupled I m (p.rsBits (w a)) fun r =>
      outer (x a) d h I p.layout (p.rsWord (w a) r + scatter m) (delta (after a) d)

private def blank (a : A) (d : Digest) (_ : Option Reference.Proof) := after a d none

private theorem baseline :
    view dims before placement x w (blank after) Algo.expect =
      before.expect [] fun h a => 𝔼 d, yes h (after a d none) := by
  simp only [view,blank,hiddenQueries,Fintype.expect_const,yes]

variable (kernel : Certified C) (covers : ∀ a, Placement.covers (placement a).data C)
  (sat : ∀ a, C.Satisfies (R1CS.Circuit.JoinSplit.Public.packFor kernel.certificate.publicSize (x a)) (w a))

include covers sat in
private theorem differenceLaw :
    view kernel.dimensions before placement x w after independent -
      view kernel.dimensions before placement x w (blank after) independent =
    hybrid kernel.dimensions before placement x w after -
      view kernel.dimensions before placement x w (blank after) Algo.expect := by
  rw [baseline,hybrid,view,view,expectDiff,expectDiff]
  apply congrArg
  funext h a
  conv_rhs => rw [← Fintype.expect_const (ι := Masks) (𝔼 d, yes h (after a d none))]
  simp only [← expect_sub_distrib,blank]
  rw [expect_comm]
  apply expect_congr rfl
  intro m _
  rw [expect_comm]
  apply expect_congr rfl
  intro d _
  rw [add_sub_cancel_left]
  refine Eq.trans (expect_congr rfl fun r _ => response
    (Review.prove kernel.dimensions (placement a) (x a) (w a) r m d) h (after a) d) ?_
  exact prepare (x a) d h (delta (after a) d) (placement a) (w a) m kernel
    ((placement a).of_cover kernel (x a) (w a) (covers a) (sat a))

include covers sat in
/-- Public inner and bridge searches followed by the real outer
commitment. Charge the prior log once for each centered observation.
No new error term comes from the two search simulations. -/
theorem compare :
    |view kernel.dimensions before placement x w after Algo.expect -
      hybrid kernel.dimensions before placement x w after| ≤
        2 * (Reference.maxCalls before : ℝ) / 2^256 := by
  let J := kernel.dimensions
  have h := differenceLaw before placement x w after kernel covers sat
  have first := RecoveryObserver.replace J before placement x w after
  have second := RecoveryObserver.replace J before placement x w (blank after)
  have eq : view J before placement x w after Algo.expect - hybrid J before placement x w after =
      (view J before placement x w after Algo.expect - view J before placement x w after independent) -
      (view J before placement x w (blank after) Algo.expect -
        view J before placement x w (blank after) independent) := by
    unfold J
    linarith only [h]
  rw [eq]
  exact (abs_sub _ _).trans ((add_le_add first second).trans (le_of_eq (by ring)))

end Review.Prefix
