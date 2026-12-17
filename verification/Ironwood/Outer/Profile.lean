module
public import Ironwood.Outer.Additive
public import Ironwood.Inner.Tower

/-! Ordinary RS, with the conservative early folds. All three encoders are
over the challenge field. No setup sampling is needed. -/
@[expose] public section
noncomputable section
namespace Ironwood
open DriftLab Binary Folding Inner
open scoped Classical
set_option synthInstance.maxSize 2048

namespace Coding.First
theorem wordBijective :
    Function.Bijective (fun a : Fin (2^64) => gf64FromU64 (UInt64.ofFin a)) :=
  (Fintype.bijective_iff_injective_and_card _).mpr ⟨by
    intro a b h
    simpa using congrArg UInt64.toFin (gf64FromU64_injective h),
    (Fintype.card_fin _).trans card_gf64.symm⟩

def wordEquiv : Fin (2^64) ≃ GF64 :=
  Equiv.ofBijective (fun a => gf64FromU64 (UInt64.ofFin a)) wordBijective
end Coding.First

namespace Outer
namespace First
abbrev schedule := RS.initial
abbrev shape := schedule.shape
abbrev logN := schedule.logN
abbrev Position := schedule.Position
abbrev certificate := RS.initial_valid
abbrev view := schedule.view (F := GF128)
abbrev stage {D : Type} := schedule.stage (F := GF128) (D := D)
end First

namespace Second
abbrev schedule := RS.middle
abbrev shape := schedule.shape
abbrev logN := schedule.logN
abbrev Position := schedule.Position
abbrev certificate := RS.middle_valid
abbrev view := schedule.view (F := GF128)
end Second

namespace RS
def domain (s : Schedule) (fits : s.logN ≤ 64) : s.Position ↪ GF128 :=
  ((Fin.castLEEmb (Nat.pow_le_pow_right (by decide : 0 < 2) fits)).trans
    Coding.First.wordEquiv.toEmbedding).trans
    ⟨algebraMap GF64 GF128, FaithfulSMul.algebraMap_injective GF64 GF128⟩

def primary := Additive.code (s := initial) (domain initial (by decide)) (by decide)
def secondary := Additive.code (s := middle) (domain middle (by decide)) (by decide)
def exitCode := Additive.code (s := Third.schedule) (domain Third.schedule (by decide)) (by decide)

variable {D : Type} (O : D → Type)
    (x : initial.Word GF128) (y : middle.Word GF128) (z : Third.schedule.Word GF128)
    (a : Code initial GF128) (b : Code middle GF128)

def entryView := initial.view a.encode x
def finalView := Third.schedule.view exitCode.encode z
def terminalDecoder : Terminal.Decoder GF128 := (exitCode.component z (by decide)).decode

def firstLink := (a.component x (by decide)).link (b.component y (by decide))
  (Link.splitColumn GF128 4 12)
def secondLink := (b.component y (by decide)).link (exitCode.component z (by decide))
  (Link.splitColumn GF128 5 7)

variable [∀ i, Fintype (O i)] [∀ i, Nonempty (O i)]

theorem first_sound (cap : initial.CodeBounds a.encode) :
    Accounted (initial.stage a.encode x O) (Log.weightedCount price) :=
  Schedule.sound a.encode x O initial_valid card_gf128 cap

theorem firstLink_sound (cap : middle.CodeBounds b.encode) :
    Accounted ((firstLink x y a b).through O) (Log.weightedCount Link.rate) :=
  Block.through_sound (a.component x (by decide)) (b.component y (by decide)) O
    (Link.splitColumn GF128 4 12) card_gf128 middle_valid cap initial_price

theorem secondLink_sound :
    Accounted ((secondLink y z b).through O) (Log.weightedCount Link.rate) :=
  Block.through_sound (b.component y (by decide)) (exitCode.component z (by decide)) O
    (Link.splitColumn GF128 5 7) card_gf128 Third.certificate
    (final_bounds exitCode) middle_price

theorem terminal_account [DecidableEq D] :
    Accounted (Terminal.finish O (finalView z) (terminalDecoder z))
      (Log.weightedCount Terminal.rate) :=
  Chain.finish_account O card_gf128 (exitCode.component z (by decide))
end RS
end Outer
end Ironwood
