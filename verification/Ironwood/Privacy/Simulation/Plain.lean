module
public import Ironwood.Privacy.Simulation.Bridge
public import Ironwood.Composition.Claim

/-! Inner-to-outer equation, independent of the mask allocation and code. -/
@[expose] public section
noncomputable section
namespace Ironwood.Privacy.Bridge
open DriftLab Ironwood.Inner Ironwood.Composition
open scoped Classical
variable {L : Layout} (I : Circuit) (a d : GF128)

/-- These are the values read at their actual addresses. In particular
the third helper has no independent random seed. -/
structure Placed (L : Layout) (I : Circuit) (words : Packed) (t : Seeds → Word) : Prop where
  packed : ∀ p, (L.opening I (t p)).words = words
  pads : ∀ p, (L.opening I (t p)).pads = p.1
  first : ∀ p, (L.opening I (t p)).r = p.2.1
  second : ∀ p, (L.opening I (t p)).s = p.2.2
  helper : ∀ p, (L.opening I (t p)).c = p.2.1^2 + p.2.2*p.1.b

def response (plan : Pads → Plan) (u : GF128) (y : Seeds) : Response :=
  ⟨plan y.1,u,y.2.1,y.2.2⟩

def Correct (words : Packed) (clear : Pads) (plan : Pads → Plan) :=
  ∀ c, (plan c).cipher = c ∧
    pairing (plan c).coeff words = score gf128Grid (plan c).coins clear

private theorem right_cancel {F : Type} [Field F] [CharP F 2] {n : ℕ}
    (a b : Scalars F n) : (a.unmask b).unmask b = a := by
  have twice (x y : F) : x+y+y = x := by rw [add_assoc,CharTwo.add_self_eq_zero,add_zero]
  have sc (k : ℕ) (x y : SC.Coins F k) : combinePairs k (combinePairs k x y) y = x := by
    induction k with
    | zero => rfl
    | succ k ih =>
      obtain ⟨⟨_,_⟩,_⟩ := x
      obtain ⟨⟨_,_⟩,_⟩ := y
      simp only [combinePairs,twice,ih]
      rfl
  have sw (k : ℕ) (x y : Messages F k) : combine k (combine k x y) y = x := by
    induction k with
    | zero => rfl
    | succ k ih =>
      obtain ⟨_,_⟩ := x
      obtain ⟨_,_⟩ := y
      simp only [combine,twice,ih]
      rfl
  have skip : a.skip + b.skip + b.skip = a.skip := funext fun _ => twice ..
  simp only [Scalars.unmask,sc,sw,skip,twice]

variable {words : Packed} {t : Seeds → Word} {clear : Pads} {plan : Pads → Plan}

theorem mixed_valid (placed : Placed L I words t) (correct : Correct words clear plan)
    (u : GF128) (p : Seeds) :
    let v := response plan u (send clear plan u p)
    (L.opening I (t p)).mixed v a d = 0 := by
  let w := L.opening I (t p)
  let ct := clear.unmask p.1
  let z := plan ct
  have eq : response plan u (send clear plan u p) = w.answer z u := by
    have h := agrees clear plan w u
    rw [placed.pads,placed.first,placed.second] at h
    exact congrArg (response plan u) h
  have helper : w.c = w.r^2 + w.s*w.pads.b := by
    rw [placed.first,placed.second,placed.pads,placed.helper]
  have inner : ∑ i, z.coeff i * w.words i = (output z w.pads).value := by
    change pairing z.coeff w.words = score gf128Grid z.coins (z.cipher.unmask w.pads)
    rw [placed.packed,placed.pads,(correct ct).1]
    exact (correct ct).2.trans (congrArg (score gf128Grid z.coins) (right_cancel clear p.1).symm)
  have ok := (w.honest z 0 u a d 0 helper).mpr inner
  rw [Opening.final,zero_mul,add_zero] at ok
  dsimp only
  rw [eq]
  exact ok

end Ironwood.Privacy.Bridge
