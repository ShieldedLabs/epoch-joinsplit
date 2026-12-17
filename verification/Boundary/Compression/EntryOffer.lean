import Boundary.Compression.FieldLocal

/-! Concrete online assignments. The attempt label includes the complete
raw family identity, never the continuation index. Different counter
orders therefore refer to exactly the same masked trial. -/
noncomputable section
namespace Ironwood.Boundary.Simulator
open DriftLab Security FieldStream Ironwood.Verifier.Query
open scoped Classical
set_option maxHeartbeats 950000
set_option maxRecDepth 5000
set_option synthInstance.maxSize 4096

def label (b : Block) : Inner.Attempts.Label :=
  ((List.ofFn (headWords b.1) ++ List.ofFn (eight b.2)).map (fun x => UInt64.ofBitVec (BitVec.ofFin x)),
    UInt64.ofBitVec (b.2.2.2.extractLsb' 64 64))

theorem label_injective : Function.Injective label := by
  intro b c eq
  have inj : Function.Injective (fun x : Limb => UInt64.ofBitVec (BitVec.ofFin x)) := by
    intro x y h
    exact congrArg (fun w : UInt64 => w.toBitVec.toFin) h
  have same := List.map_injective_iff.mpr inj (congrArg Prod.fst eq)
  obtain ⟨cv,block⟩ := List.append_inj same (by simp)
  exact Prod.ext (headWords.injective (List.ofFn_injective cv))
    (eight.injective (List.ofFn_injective block))

def masked (b : Block) : Composition.Masked where
  publicKey := Entry.request (label b)
  clear _ := Entry.request (label b)
  read _ := Equiv.refl _
  same _ := rfl

theorem masked_iff (b c : Block) : masked b = masked c ↔ b = c := by
  refine ⟨fun eq => label_injective ?_,congrArg masked⟩
  exact congrArg (fun m : Composition.Masked => m.publicKey.2) eq

def initialEquiv (b : Block) : (Fin 32 × Entry.High) ≃ Composition.Draw (masked b) where
  toFun p := (p.1,.inl p.2)
  invFun p := (p.1,Sum.elim id Fin.elim0 p.2)
  left_inv _ := rfl
  right_inv p := by
    change Fin 32 × (Entry.High ⊕ Fin 0) at p
    rcases p with ⟨t,x | z⟩
    · rfl
    · exact Fin.elim0 z

def pinRequest (s : Online.Stamp) : Request := ⟨.first s,.entry⟩
def initialRequest (s : Online.Stamp) (p : Online.EntryPin) (b : Block) : Request :=
  ⟨.inner s p,masked b⟩

theorem pin_iff (s t : Online.Stamp) : pinRequest s = pinRequest t ↔ s = t := by
  exact ⟨fun eq => Online.Context.first.inj (congrArg Sigma.fst eq),congrArg pinRequest⟩

theorem initial_iff (s t : Online.Stamp) (p q : Online.EntryPin) (b c : Block) :
    initialRequest s p b = initialRequest t q c ↔ s = t ∧ p = q ∧ b = c := by
  constructor
  · intro eq
    obtain ⟨rfl,rfl⟩ := Online.Context.inner.inj (congrArg Sigma.fst eq)
    exact ⟨rfl,rfl,(masked_iff _ _).mp (eq_of_heq (Sigma.mk.inj_iff.mp eq).2)⟩
  · rintro ⟨rfl,rfl,rfl⟩; rfl

def tagEquiv (b : Block) :=
  initSplit.trans (Equiv.prodCongr (initialEquiv b) (Equiv.refl _))

theorem tag_local (b : Block) : Local (tagEquiv b) := by
  intro y r s i eq
  exact init_local ((initialEquiv b).symm y) r s i eq

def pinOffer {h : Online.Log} {c : Codec} (s : Online.Stamp) (b : Block)
    (fresh : h.lookup (pinRequest s) = none) : Offer h c :=
  offer (pinRequest s) (by simp [pinRequest]) fresh b pinSplit (by decide) pin_local

def initialOffer {h : Online.Log} {c : Codec} (s : Online.Stamp) (p : Online.EntryPin) (b : Block)
    (fresh : h.lookup (initialRequest s p b) = none) : Offer h c :=
  offer (initialRequest s p b) (by simp [initialRequest]) fresh b (tagEquiv b) (by decide) (tag_local b)

theorem read_pin {c : Codec} {b : Block} (clear : Clear c b 10)
    (p : Entry.Pins) (t : Speculation.Tape) :
    let r := stream (applyTable (install pinSplit c b p) t) b 10
    (Entry.entrySplit r).2.1 = p ∧ (r 0).1 = (t (key b 0)).1 ∧
    (Entry.entrySplit r).2.2 = (Entry.entrySplit (stream t b 10)).2.2 := by
  have h := reveals pinSplit pin_local (by decide) clear p t
  exact ⟨congrArg Prod.fst h,congrArg (fun z => z.2.1) h,congrArg (fun z => z.2.2) h⟩

theorem read_trial {c : Codec} {b : Block} (clear : Clear c b 4)
    (y : Composition.Draw (masked b)) (t : Speculation.Tape) :
    let r := stream (applyTable (install (tagEquiv b) c b y) t) b 4
    Entry.trial r (label b) = y ∧ (r 0).1 = (t (key b 0)).1 ∧
      (Entry.innerSplit r).2.1.2 = (Entry.innerSplit (stream t b 4)).2.1.2 ∧
      (Entry.innerSplit r).2.2.2 = (Entry.innerSplit (stream t b 4)).2.2.2 := by
  have h := reveals (tagEquiv b) (tag_local b) (by decide) clear y t
  exact ⟨congrArg Prod.fst h,congrArg (fun z => z.2.1) h,congrArg (fun z => z.2.2.1) h,
    congrArg (fun z => z.2.2.2) h⟩

end Ironwood.Boundary.Simulator
