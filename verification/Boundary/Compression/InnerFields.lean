import Boundary.Compression.Exclusions
import Boundary.Compression.EntryOffer

/-! One family of squeeze keys per submitted inner trial. Its work
bits and all field values are sampled before applying the filters.
Changing pads relabels the clear request but preserves those raw values. -/
noncomputable section
namespace Ironwood.Boundary.Simulator
open DriftLab Ironwood.Inner FieldStream
open scoped Classical
set_option maxHeartbeats 1000000
set_option maxRecDepth 4500
set_option synthInstance.maxSize 4096

inductive Stage where
  | init
  | skip
  | step (n : ℕ)
  | mix
  | frob (n : ℕ)

def Stage.bits : Stage → ℕ
  | .init => 5
  | .skip => 8
  | .step _ => 6
  | .mix | .frob _ => 4

def Stage.count : Stage → ℕ
  | .init => 14
  | .mix => 3
  | _ => 1

def Stage.more : Stage → ℕ
  | .init => 4
  | .mix => 1
  | _ => 0

def Stage.extra : Stage → ℕ
  | .init => 7
  | .mix => 5
  | _ => 1

abbrev Stage.Coins (s : Stage) := Fin (2^s.bits) × (Fin s.count → GF128)

theorem Stage.fits (s : Stage) : s.bits ≤ 64 := by cases s <;> simp [bits]
theorem Stage.size (s : Stage) : 3+s.more*8 = s.count*2+s.extra := by cases s <;> rfl
theorem Stage.limit (s : Stage) : s.more < 2^64 := by cases s <;> norm_num [more]

inductive Round : Stage → Type
  | init : Round .init
  | skip (k : LaneSkip.Request Unit GF128 21) : Round .skip
  | step (n : ℕ) (k : Sumcheck.Request (R1CS.Input Unit GF128 21 × GF128) GF128 21 n) :
      Round (.step n)
  | mix (t : R1CS.Terminal Unit GF128 21) (m : GF128 × GF128) : Round .mix
  | frob (n : ℕ) (t : Frobenius.State Unit GF128 Composition.N (n+1)) (m : GF128) :
      Round (.frob n)

namespace Round
variable {s : Stage}

def query : Round s → Ironwood.Inner.Query Unit GF128 Empty Composition.N 10 4
  | .init => .prior (.later (.inr (.inl ())))
  | .skip k => .prior (.skip k)
  | .step n k => .step n k
  | .mix t m => .prior (.mix t m)
  | .frob n t m => .prior (.later (.inl ⟨n,t,m⟩))

def request (q : Round s) (b : Block) : Composition.Request := (q.query,label b)

theorem price (q z : Round s) (b : Block) :
    Composition.fee (q.request b) = Composition.fee (z.request b) := by
  unfold Composition.fee
  rw [price_eq,price_eq]
  cases q <;> cases z <;> rfl

def parse (b : Block) : (q : Round s) → s.Coins ≃ Composition.Trial (q.request b)
  | .init => Equiv.prodCongr (Equiv.refl _) (Entry.high.trans (unexcluded _))
  | .skip _ => Equiv.prodCongr (Equiv.refl _) ((Equiv.funUnique (Fin 1) GF128).trans skipClass)
  | .step _ k => Equiv.prodCongr (Equiv.refl _)
      ((Equiv.funUnique (Fin 1) GF128).trans (stepClass (k.1.y 0)))
  | .mix .. => Equiv.prodCongr (Equiv.refl _) (unexcluded _)
  | .frob .. => Equiv.prodCongr (Equiv.refl _)
      ((Equiv.funUnique (Fin 1) GF128).trans (unexcluded _))

def hide (b : Block) (q : Round s) (interpret : Composition.Pads → Round s) : Composition.Masked where
  publicKey := q.request b
  clear p := (interpret p).request b
  read p := (parse b q).symm.trans (parse b (interpret p))
  same p := price (interpret p) q b

theorem read (b : Block) (q : Round s) (interpret : Composition.Pads → Round s)
    (p : Composition.Pads) (x : s.Coins) :
    (hide b q interpret).read p (parse b q x) = parse b (interpret p) x := by
  exact congrArg (parse b (interpret p)) ((parse b q).symm_apply_apply x)

theorem family_inj {t : Stage} {b c : Block} {q : Round s} {j : Round t}
    {u : Composition.Pads → Round s} {v : Composition.Pads → Round t}
    (eq : hide b q u = hide c j v) : b = c :=
  label_injective (congrArg (fun m : Composition.Masked => m.publicKey.2) eq)

def split (b : Block) (q : Round s) :=
  (workFields s.fits s.size).trans (Equiv.prodCongr (parse b q) (Equiv.refl _))

theorem locality (b : Block) (q : Round s) : Local (split b q) := by
  intro y r u i eq
  exact work_local s.fits s.size ((parse b q).symm y) r u i eq

def assign {h : Online.Log} {c : Codec} (a : Online.Stamp) (p : Online.EntryPin)
    (b : Block) (q : Round s) (u : Composition.Pads → Round s)
    (fresh : h.lookup ⟨.inner a p,hide b q u⟩ = none) : Offer h c :=
  offer _ (by simp) fresh b (split b q) s.limit (locality b q)

end Round
end Ironwood.Boundary.Simulator
