import Review.InnerLaw

/-! The bridge simulator samples two response scalars instead of two
private helpers. Only the independent mask contributes to the weighted
sum. The same nonce search now has exactly the same key for every trial. -/
noncomputable section
namespace Review.Batching
open Fields Finset
open DriftLab Ironwood Boundary Inner InnerCheck Composition Check
open Privacy.RS
open Privacy.RS.Concrete (scatter)
open scoped Privacy.Bridge Classical BigOperators
set_option synthInstance.maxSize 5000
set_option maxRecDepth 5000
set_option maxHeartbeats 650000
open InnerSender (releaseEq)
attribute [local irreducible] work nonces released Finset.expect

abbrev Pair := GF128 × GF128
abbrev History := Log Composition.Answer

variable (p : Placement.Checked) {n : ℕ} (w : R1CS.Witness n) (m : Masks)

private theorem mixEq {a b : Response} (eq : a = b) {f g : History → Pair → ℝ}
    (ok : ∀ l y, f l y = g l y) :
    released (ask (O := Composition.Answer) (.mix a)) f =
      released (ask (O := Composition.Answer) (.mix b)) g := by
  subst b
  exact releaseEq _ ok

theorem weighted (r : Privacy.Bridge.Seeds) (weights : Masks) :
    Outer.Equation.dot (scatter weights) (p.rsWord w r + scatter m) =
    Outer.Equation.dot (scatter weights) (scatter m) := by
  simp only [Outer.Equation.dot,LinearMap.coe_mk,AddHom.coe_mk]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  by_cases marked : Privacy.Mask.marked 13 (Commitment.Address.flat i j)
  · have eq := p.rsInstall w r m ⟨(i,j),marked⟩
    congr 1
    refine eq.trans ?_
    symm; exact dite_eq_left marked
  · have zero : scatter weights i j = 0 := dite_eq_right marked
    rw [zero,zero_mul,zero_mul]

def simulate (ids : List UInt32) (z : Plan) (xy : Pair) : Check Composition.Answer Result := do
  let u ← ask (O := Composition.Answer) (.respond z)
  require (u ≠ 0)
  let response : Response := ⟨z,u,xy.1,xy.2⟩
  let (a,d) ← ask (O := Composition.Answer) (.mix response)
  let weights ← ask (O := Composition.Answer) (.weights z.origin)
  let v := scatter weights
  let batch : Batch := ⟨response,a,d,v,Outer.Equation.dot v (scatter m)⟩
  let (i,α) ← work ids batch
  require (α ≠ 0)
  pure ⟨batch,i,α⟩

variable (pad : Pads) (z : Plan) (u : GF128)

def respond (rs : Pair) : Pair :=
  let v := (Privacy.Bridge.opening (pad,rs)).answer z u
  (v.x,v.y)

def helpers (xy : Pair) : Pair :=
  ((xy.1 - (Privacy.Bridge.opening (pad,0,0)).root z)/u,
   (xy.2 - lambda z.coins*pad.a)/u^2)

def changeHelpers (nz : u ≠ 0) : Pair ≃ Pair where
  toFun := respond pad z u
  invFun := helpers pad z u
  left_inv rs := by
    simp only [respond,helpers,Privacy.Bridge.opening,Opening.answer,Opening.root,
      add_sub_cancel_left,mul_div_cancel_left₀ _ nz,mul_div_cancel_left₀ _ (pow_ne_zero 2 nz)]
  right_inv xy := by
    simp only [respond,helpers,Privacy.Bridge.opening,Opening.answer,Opening.root,
      mul_div_cancel₀ _ nz,mul_div_cancel₀ _ (pow_ne_zero 2 nz),add_sub_cancel]

attribute [local irreducible] Placement.Checked.rsWord scatter Layout.opening Outer.Equation.dot
variable (I : Circuit) {v : Packed}
  (placed : Privacy.Bridge.Placed p.layout I v (fun r => p.rsWord w r + scatter m))

include placed in
private theorem answerEq (rs : Pair) :
    (p.layout.opening I (p.rsWord w (pad,rs) + scatter m)).answer z u =
      ⟨z,u,(respond pad z u rs).1,(respond pad z u rs).2⟩ := by
  have h := placed.pads (pad,rs)
  have a := placed.first (pad,rs)
  have b := placed.second (pad,rs)
  dsimp only at h a b
  simp only [Opening.answer,Opening.root,h,a,b]
  rfl

include placed in
theorem exchange (ids : List UInt32) (pay : Pair → History → Result → ℝ) :
    (𝔼 rs : Pair, released (send ids (p.layout.opening I (p.rsWord w (pad,rs) + scatter m)) z)
      (pay rs)) =
    𝔼 xy : Pair, released (simulate m ids z xy) fun l r =>
      pay (helpers pad z r.batch.response.u xy) l r := by
  simp only [send,simulate,released_bind,released_pure]
  rw [InnerSender.releaseMean,InnerSender.releaseMean]
  apply releaseEq
  intro initial u
  by_cases nz : u = 0
  · subst u
    simp only [require,ne_eq,not_true,ite_false,released,logged,Option.elim_none]
  apply Fintype.expect_equiv (changeHelpers pad z u nz)
  intro rs
  have ans := answerEq p w m pad z u I placed rs
  have mu (weights : Masks) :
      (p.layout.opening I (p.rsWord w (pad,rs) + scatter m)).mask (scatter weights) =
      Outer.Equation.dot (scatter weights) (scatter m) := by
    rw [← weighted p w m (pad,rs) weights]
    unfold Layout.opening Outer.Equation.dot
    rfl
  have place (a : Masks) : Privacy.Mask.Weights.place a = scatter a := by
    rw [Privacy.Mask.Weights.place_eq]; unfold scatter; rfl
  simp only [Opening.respond,ans,place,changeHelpers,Equiv.coe_fn_mk]
  apply releaseEq
  intro l e
  apply mixEq ans
  intro la ad
  apply releaseEq
  intro lw weights
  have back : helpers pad z u (respond pad z u rs) = rs := (changeHelpers pad z u nz).left_inv rs
  erw [mu weights,back]

end Review.Batching
