module
public import Ironwood.Composition.Bridge

/-! At fixed challenges, change the 114 pads and the two fresh helpers
into the ciphertext and the two public responses. C is a deterministic
function of the inverse. It never contributes a random dimension. -/
@[expose] public section
noncomputable section
namespace Ironwood.Privacy.Bridge
open DriftLab Ironwood.Inner Ironwood.Composition
open scoped Classical

variable {F : Type} [Field F] [CharP F 2]

private theorem twice (a b : F) : a + (a + b) = b := by
  rw [← add_assoc,CharTwo.add_self_eq_zero,zero_add]

private theorem rounds (n : ℕ) (a b : SC.Coins F n) :
    combinePairs n a (combinePairs n a b) = b := by
  induction n with
  | zero => rfl
  | succ n ih =>
    obtain ⟨⟨_,_⟩,_⟩ := a
    obtain ⟨⟨_,_⟩,_⟩ := b
    simp only [combinePairs,twice,ih]
    rfl

private theorem switch (n : ℕ) (a b : Messages F n) :
    combine n a (combine n a b) = b := by
  induction n with
  | zero => rfl
  | succ n ih =>
    obtain ⟨_,_⟩ := a
    obtain ⟨_,_⟩ := b
    simp only [combine,twice,ih]
    rfl

theorem cancel {n : ℕ} (a b : Scalars F n) : a.unmask (a.unmask b) = b := by
  have skip : a.skip + (a.skip + b.skip) = b.skip := funext fun _ => twice ..
  simp only [Scalars.unmask,rounds,switch,twice,skip]

@[instance_reducible] def messageSpace (A : Type) [Fintype A] : (n : ℕ) → Fintype (Messages A n)
  | 0 => inferInstanceAs (Fintype Unit)
  | n+1 =>
    let _ := messageSpace A n
    inferInstanceAs (Fintype (A × Messages A n))

private def zeros (A : Type) [Zero A] : (n : ℕ) → Messages A n
  | 0 => ()
  | n+1 => (0,zeros A n)

scoped instance : Nonempty Pads :=
  ⟨⟨0,zeros _ 21,0,0,zeros _ 7⟩⟩

scoped instance : Fintype Pads :=
  let _ := messageSpace (GF128 × GF128) 21
  let _ := messageSpace GF128 7
  let e : (LaneSkip.Message GF128 × Messages (GF128 × GF128) 21 ×
      GF128 × GF128 × Messages GF128 7) ≃ Pads :=
    ⟨fun (s,m,a,b,f) => ⟨s,m,a,b,f⟩,fun p => (p.skip,p.rounds,p.a,p.b,p.frob),
      fun _ => rfl,fun _ => rfl⟩
  Fintype.ofEquiv _ e

abbrev Seeds := Pads × GF128 × GF128

/- The public plan may depend on the ciphertext. -/
variable (clear : Pads) (plan : Pads → Plan) {u : GF128}

def opening (p : Seeds) : Opening :=
  ⟨0,p.1,p.2.1,p.2.2,p.2.1^2 + p.2.2*p.1.b,0⟩

def send (u : GF128) (p : Seeds) : Seeds :=
  let ct := clear.unmask p.1
  let v := (opening p).answer (plan ct) u
  (ct,v.x,v.y)

def read (u : GF128) (t : Seeds) : Seeds :=
  let p := clear.unmask t.1
  let z := plan t.1
  let S := (opening (p,0,0)).root z
  (p,(t.2.1 - S)/u,(t.2.2 - lambda z.coins*p.a)/u^2)

/-- The other fields of Opening do not occur in the responses. -/
theorem agrees (w : Opening) (u : GF128) :
    let p : Seeds := (w.pads,w.r,w.s)
    let v := w.answer (plan (clear.unmask w.pads)) u
    send clear plan u p = (clear.unmask w.pads,v.x,v.y) := rfl

def exchange (nz : u ≠ 0) : Seeds ≃ Seeds where
  toFun := send clear plan u
  invFun := read clear plan u
  left_inv p := by
    simp only [send,read,Opening.answer,Opening.root,opening,cancel,add_sub_cancel_left,
      mul_div_cancel_left₀ _ nz,mul_div_cancel_left₀ _ (pow_ne_zero 2 nz)]
  right_inv t := by
    simp only [send,read,Opening.answer,Opening.root,opening,cancel,
      mul_div_cancel₀ _ nz,mul_div_cancel₀ _ (pow_ne_zero 2 nz),add_sub_cancel]

end Ironwood.Privacy.Bridge
