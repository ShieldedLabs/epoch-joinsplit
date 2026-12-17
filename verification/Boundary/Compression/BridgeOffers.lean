import Boundary.Compression.BridgeFrames
import Boundary.Compression.InnerFields

/-! Concrete bridge assignments. The response carries the raw family
identity through the plan. Every later bridge key contains the data
needed to reconstruct its own family from that identity and the table. -/
noncomputable section
namespace Ironwood.Boundary.Simulator.Bridge
open Ironwood.Inner Security FieldStream Ironwood.Composition
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 5000
set_option synthInstance.maxSize 5000

def asPair : (Fin 2 → GF128) ≃ GF128 × GF128 where
  toFun z := (z 0,z 1)
  invFun z := ![z.1,z.2]
  left_inv z := by funext i; fin_cases i <;> rfl
  right_inv _ := rfl

def responseSplit := (untagged (n := 0) (k := 1) (extra := 2) rfl).trans
  (Equiv.prodCongr (Equiv.funUnique (Fin 1) GF128) (Equiv.refl _))

def mixingSplit := (untagged (n := 0) (k := 2) (extra := 0) rfl).trans
  (Equiv.prodCongr asPair (Equiv.refl _))

def weightsSplit := untagged (n := 562) (k := 2248) (extra := 4) rfl

def alphaSplit := (workFields (bits := 8) (n := 0) (k := 1) (extra := 1)
  (by decide) rfl).trans
  (Equiv.prodCongr (Equiv.prodCongr (Equiv.refl _) (Equiv.funUnique (Fin 1) GF128)) (Equiv.refl _))

theorem single {A R : Type} (e : FieldStream.Batch 0 ≃ A × R) : Local e := by
  intro a r s i eq
  have same : r = s := by funext j; rwa [show j = i by omega]
  rw [same]

theorem weights_local : Local weightsSplit := untagged_local _

variable {h : Online.Log} {c : Codec} (s : Online.Stamp) (p : Online.EntryPin)

def request (q : Composition.Key) : Request := ⟨.bridge s p,q⟩

def responseOffer (b : Block) (plan : Plan)
    (fresh : h.lookup (request s p (.respond plan)) = none) : Offer h c :=
  offer _ (by simp [request]) fresh b responseSplit (by decide) (single _)

def mixOffer (b : Block) (v : Response)
    (fresh : h.lookup (request s p (.mix v)) = none) : Offer h c :=
  offer _ (by simp [request]) fresh b mixingSplit (by decide) (single _)

def weightsOffer (b : Block)
    (fresh : h.lookup (request s p (.weights (label b))) = none) : Offer h c :=
  offer _ (by simp [request]) fresh b weightsSplit (by decide) weights_local

def maskOffer (b : Block) (v : Composition.Batch) (n : UInt32)
    (fresh : h.lookup (request s p (.mask v n)) = none) : Offer h c :=
  offer _ (by simp [request]) fresh b alphaSplit (by decide) (single _)

/-- In particular the weights are determined before a speculative
mask call, even when only the weight CV is publicly available. -/
theorem weights_read {b : Block} (clear : Clear c b 562)
    (y : Fin 2248 → GF128) (t : Speculation.Tape) :
    let z := stream (applyTable (install weightsSplit c b y) t) b 562
    (weightsSplit z).1 = y ∧ (z 0).1 = (t (FieldStream.key b 0)).1 ∧
      (weightsSplit z).2.2 = (weightsSplit (stream t b 562)).2.2 := by
  have eq := reveals weightsSplit weights_local (by decide) clear y t
  exact ⟨congrArg Prod.fst eq,congrArg (fun x => x.2.1) eq,congrArg (fun x => x.2.2) eq⟩

def trialFamily (f : Channel.Table) (b : Block) (v : Composition.Batch) (n : UInt32) :=
  mask f (weights f (mix f b v.response.x v.response.y)) v.mu n

inductive Names (f : Channel.Table) : Composition.Key → Block → Prop
  | response (z : Plan) (b : Block) (origin : z.origin = label b) : Names f (.respond z) b
  | mixing (v : Response) (b : Block) (origin : v.plan.origin = label b) :
      Names f (.mix v) (mix f b v.x v.y)
  | array (b : Block) : Names f (.weights (label b)) b
  | alpha (v : Composition.Batch) (b : Block) (n : UInt32)
      (origin : v.response.plan.origin = label b) : Names f (.mask v n) (trialFamily f b v n)

theorem Names.unique {f : Channel.Table} {q : Composition.Key} {b g : Block}
    (left : Names f q b) (right : Names f q g) : b = g := by
  cases left with
  | response z b origin =>
    cases right with
    | response _ c other => exact label_injective (origin.symm.trans other)
  | mixing v b origin =>
    cases right with
    | mixing _ c other => rw [label_injective (origin.symm.trans other)]
  | array b =>
    generalize eq : label b = i at right
    cases right
    exact label_injective eq
  | alpha v b n origin =>
    cases right with
    | alpha _ c _ other => rw [label_injective (origin.symm.trans other)]

end Ironwood.Boundary.Simulator.Bridge
