import Review.Outer.Unique
import Review.Outer.StageRisk

/-! The bridge between the entry query and the first outer fold.
Use the final inner label for the weights. Bind both responses, the
mixing coefficients and the weighted sum before starting work search.
A zero scalar at the winning nonce refuses the attempt. -/
noncomputable section
namespace Review.Batching
open Drift Ironwood Inner Boundary Check Composition
open scoped Classical BigOperators
set_option synthInstance.maxSize 5000
set_option maxRecDepth 5000
set_option maxHeartbeats 400000

def nonces := (List.finRange UInt32.size).map UInt32.ofFin

structure Result where
  batch : Batch
  nonce : UInt32
  alpha : GF128

def Result.proof (r : Result) : Reference.BridgeProof :=
  let b := r.batch
  ⟨b.response.x,b.response.y,b.response.plan.origin,b.mu,r.nonce⟩

variable (ids : List UInt32) (w : Opening) (z : Plan)

def work (b : Batch) : Check Composition.Answer (UInt32 × GF128) :=
  Search.find (.mask b) (fun _ => Equiv.refl (Fin 256 × GF128)) ids

def send : Check Composition.Answer Result := do
  let u ← ask (O := Composition.Answer) (.respond z)
  require (u ≠ 0)
  let (a,d) ← ask (O := Composition.Answer) (.mix (w.answer z u))
  let weights ← ask (O := Composition.Answer) (.weights z.origin)
  let batch := w.respond z u a d (Privacy.Mask.Weights.place weights)
  let (i,α) ← work ids batch
  require (α ≠ 0)
  pure ⟨batch,i,α⟩

def Valid (w : Opening) (z : Plan) :=
  w.c = w.r^2 + w.s*w.pads.b ∧ ∑ i, z.coeff i * w.words i = (output z w.pads).value

theorem replay (l : Log Composition.Answer) (r : Result) (ok : Pass l (send ids w z) r) :
    (∃ h : r.batch.response.plan = z,
      Pass l (Reference.bridge z r.proof) (⟨r.batch,h⟩,r.alpha)) ∧
    (Valid w z → w.final r.batch r.alpha = 0) := by
  simp only [send,pass_bind,pass_require,pass_ask,pass_pure] at ok
  obtain ⟨u,hu,_,nz,⟨a,d⟩,hm,v,hv,⟨i,α⟩,won,_,active,rfl⟩ := ok
  let weights := Privacy.Mask.Weights.place v
  let b := w.respond z u a d weights
  have hit : l.lookup (.mask b i) = some (0,α) :=
    Search.winner (O := Composition.Answer) (.mask b)
      (fun _ => Equiv.refl (Fin 256 × GF128)) l ids i α won
  constructor
  · refine ⟨rfl,?_⟩
    simp only [Reference.bridge,pass_bind,pass_ask,pass_require,pass_pure]
    exact ⟨u,hu,(),nz,(a,d),hm,v,hv,(0,α),hit,(),⟨rfl,active⟩,rfl⟩
  exact fun valid => (w.honest z weights u a d α valid.1).mpr valid.2

theorem distinct : nonces.Nodup :=
  (List.nodup_finRange _).map (show Function.Injective UInt32.ofFin from
    (show Function.LeftInverse UInt32.toFin UInt32.ofFin from UInt32.toFin_ofFin).injective)

private theorem guard {free : Composition.Key → Prop} {p : Prop} [Decidable p]
    {f : Unit → Check Composition.Answer Result}
    (ok : Sender.unique free (f ()).run) : Sender.unique free (require p >>= f).run := by
  by_cases h : p
  · simpa only [Bind.bind,Check.bind,require,h,ite_true,Algo.bind] using ok
  simp only [Bind.bind,Check.bind,require,h,ite_false,Algo.bind]
  trivial

theorem once (nodup : ids.Nodup) :
    Sender.unique (fun _ => True) (send ids w z).run := by
  refine ⟨trivial,fun u => ?_⟩
  dsimp only [Algo.bind]
  apply guard
  refine ⟨⟨trivial,nofun⟩,fun ad => ⟨⟨⟨trivial,nofun⟩,nofun⟩,fun weights => ?_⟩⟩
  dsimp only [Algo.bind]
  let b := w.respond z u ad.1 ad.2 (Privacy.Mask.Weights.place weights)
  apply Sender.trials (.mask b) (O := Composition.Answer)
    (fun _ => Equiv.refl (Fin 256 × GF128)) ids
  · exact nodup.map (by intro i j h; cases h; rfl)
  · exact fun _ _ => ⟨⟨⟨trivial,nofun⟩,nofun⟩,nofun⟩
  · intro _ _ y
    apply guard
    trivial

open Sender Finset
attribute [local irreducible] Finset.expect

private theorem nonzero (f : GF128 → Unit → Check Composition.Answer Result)
    (pay : Result → ℝ) {b : ℝ} (pos : 0 ≤ b)
    (next : ∀ x, x ≠ 0 → risk (f x ()) pay ≤ b) :
    (𝔼 x, risk (require (x ≠ 0) >>= f x) pay) ≤ unitLoss + b := by
  have eq : (𝔼 x : GF128, ((if x = 0 then (1:ℝ) else 0) + b)) = unitLoss + b := by
    rw [expect_add_distrib,Fintype.expect_const,expect_eq_sum_div_card]
    norm_num [card_gf128,unitLoss]
  rw [← eq]
  apply expect_le_expect
  intro x _
  split
  · subst x
    simp only [Bind.bind,Check.bind,require,ne_eq,not_true,ite_false,Algo.bind,risk,mean,Option.elim_none]
    exact le_add_of_nonneg_right pos
  · rename_i nz
    rw [risk.bind,risk.guard _ nz,zero_add]
    exact next x nz

/-- Two forbidden field elements and exhaustion of the work search.
The continuation may inspect the entire successful batch and nonce. -/
theorem bound (pay : Result → ℝ) {b : ℝ} (pos : 0 ≤ b) (cap : ∀ r, pay r ≤ b) :
    risk (send nonces w z) pay ≤ 3 * unitLoss + b := by
  rw [send,risk.bind,risk.ask]
  rw [show 3 * unitLoss + b = unitLoss + (unitLoss + (unitLoss + b)) by ring]
  apply nonzero _ _ (add_nonneg unitPos (add_nonneg unitPos pos))
  intro u _
  rw [risk.bind,risk.ask]
  apply expect_le univ_nonempty
  intro ad _
  rw [risk.bind,risk.ask]
  apply expect_le univ_nonempty
  intro weights _
  rw [risk.bind,work]
  refine (risk.find _ _ _ _ (add_nonneg unitPos pos) ?_).trans
    (add_le_add_left (searchLoss (by rw [nonces,List.length_map,List.length_finRange]; decide)) _)
  intro i
  apply nonzero _ _ pos
  intro α _
  rw [risk.pure]
  exact cap _

end Review.Batching
