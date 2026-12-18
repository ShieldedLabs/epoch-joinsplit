import Ironwood.Composition.Interpret
import Boundary.Compression.Exclusions
import Boundary.Compression.EntryOffer

/-! One family of squeeze keys per submitted inner trial. Its work
bits and all field values are sampled before applying the filters.
Changing pads relabels the clear request but preserves those raw values. -/
noncomputable section
namespace Ironwood.Boundary.Simulator
open Drift Ironwood.Inner FieldStream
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
  | step (n : ℕ) (k : Sumcheck.Request (Ironwood.BinaryR1CS.Input Unit GF128 21 × GF128) GF128 21 n) :
      Round (.step n)
  | mix (t : Ironwood.BinaryR1CS.Terminal Unit GF128 21) (m : GF128 × GF128) : Round .mix
  | frob (n : ℕ) (t : Frobenius.State Unit GF128 Composition.N (n+1)) (m : GF128) :
      Round (.frob n)

namespace Round
variable {s : Stage}

def question : Round s → Composition.Question
  | .init => .packet
  | .skip k => .skip k.1.2 k.2
  | .step n k => .step n k.1 k.2
  | .mix t m => .mix t m
  | .frob n t m => .frob n t m

def query (q : Round s) := q.question.localKey

def request (q : Round s) (b : Block) : Composition.Request := (q.query,label b)

def parse (b : Block) : (q : Round s) → s.Coins ≃ Composition.Trial (q.request b)
  | .init => Equiv.prodCongr (Equiv.refl _) (Entry.high.trans (unexcluded _))
  | .skip _ => Equiv.prodCongr (Equiv.refl _) ((Equiv.funUnique (Fin 1) GF128).trans skipClass)
  | .step _ k => Equiv.prodCongr (Equiv.refl _)
      ((Equiv.funUnique (Fin 1) GF128).trans (stepClass (k.1.y 0)))
  | .mix .. => Equiv.prodCongr (Equiv.refl _) (unexcluded _)
  | .frob .. => Equiv.prodCongr (Equiv.refl _)
      ((Equiv.funUnique (Fin 1) GF128).trans (unexcluded _))

def draw (b : Block) (q : Round s) :=
  Composition.encodeDraw question (label b) (parse b) q

def hide (b : Block) (q : Round s) (u : Composition.Pads → Round s) :=
  Composition.interpret question (label b) (parse b) q u

theorem read (b : Block) (q : Round s) (u : Composition.Pads → Round s)
    (p : Composition.Pads) (x : s.Coins) :
    (hide b q u).read p (draw b q x) = parse b (u p) x :=
  Composition.read_interpret question (label b) (parse b) q u p x

theorem family_inj {t : Stage} {b c : Block} {q : Round s} {j : Round t}
    {u : Composition.Pads → Round s} {v : Composition.Pads → Round t}
    (eq : hide b q u = hide c j v) : b = c :=
  label_injective (congrArg (fun m : Composition.Masked => m.publicKey.2) eq)

def split (b : Block) (q : Round s) :=
  (workFields s.fits s.size).trans (Equiv.prodCongr (draw b q) (Equiv.refl _))

theorem locality (b : Block) (q : Round s) : Local (split b q) := by
  intro y r u i eq
  exact work_local s.fits s.size ((draw b q).symm y) r u i eq

def assign {h : Online.Log} {c : Codec} (a : Online.Stamp) (p : Online.EntryPin)
    (b : Block) (q : Round s) (u : Composition.Pads → Round s)
    (fresh : h.lookup ⟨.inner a p,hide b q u⟩ = none) : Offer h c :=
  offer _ (by simp) fresh b (split b q) s.limit (locality b q)

end Round
end Ironwood.Boundary.Simulator
