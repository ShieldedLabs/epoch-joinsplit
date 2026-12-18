module
public import Ironwood.Online.Binding

/-! Instantiate one local proof per public context. The stage proofs see
only their own queries, and the two links use exactly their adjacent words. -/
@[expose] public section
noncomputable section
namespace Ironwood.Online
open DriftLab Outer Outer.Family Inner Commitment Routes
open scoped Classical

structure Setup where
  first : RS.Code First.schedule GF128
  second : RS.Code Second.schedule GF128

structure Valid (s : Setup) : Prop where
  first : First.schedule.CodeBounds s.first.encode
  second : Second.schedule.CodeBounds s.second.encode

variable (s : Setup) (l : Log) (a b c : Stamp)

abbrev start := First.stage (s.first.encode) (one l a) Closed
abbrev left := RS.firstLink (one l a) (two l b) s.first s.second
abbrev right := RS.secondLink (two l b) (three l c) s.second
abbrev finish := Terminal.finish Closed (RS.finalView (three l c))
  (RS.terminalDecoder (three l c))

def charge : (i : Context) → DriftLab.Log (Reply i) → ℝ
  | .raw => Commitment.cost
  | .inner .. | .bridge .. => fun _ => 0
  | .first _ => DriftLab.Log.weightedCount price
  | .second .. => DriftLab.Log.weightedCount Link.rate
  | .third .. => DriftLab.Log.weightedCount Link.rate
  | .terminal .. => DriftLab.Log.weightedCount Terminal.rate

def guard : Allowance Commitment.cost where
  value h := if Safe LaneCodec.iv h then 0 else 1
  empty := by simp [Commitment.Safe,Chain.failed]
  nonneg _ := by split <;> simp
  drift := guard_drift LaneCodec.iv

variable {s} (ok : Valid s)

def firstProof (ok : Valid s) (x : First.schedule.Word GF128) :=
  (RS.first_sound Closed x s.first ok.first).choose

def secondProof (ok : Valid s) (x : First.schedule.Word GF128) (y : Second.schedule.Word GF128) :=
  (RS.firstLink_sound Closed x y s.first s.second ok.second).choose

def thirdProof (s : Setup) (y : Second.schedule.Word GF128) (z : Third.schedule.Word GF128) :=
  (RS.secondLink_sound Closed y z s.second).choose

def terminalProof (z : Third.schedule.Word GF128) :=
  (RS.terminal_account Closed z).choose

/-- A component spends nothing on another component's queries. -/
def unused {Q : Type} {O : Q → Type} [DecidableEq Q]
    [∀ i, Fintype (O i)] [∀ i, Nonempty (O i)] : Allowance (fun _ : DriftLab.Log O => 0) :=
  ⟨fun _ => 0,rfl,fun _ => le_rfl,by simp [HasDrift]⟩

/-- The first stamp fixes both codes before any stage query. Every
later context contains that same stamp, including speculative queries. -/
abbrev Codes := Stamp → Setup

variable {codes : Codes}

def localAt (ok : ∀ a, Valid (codes a)) (l : Log) : (i : Context) → Allowance (charge i)
  | .raw => guard
  | .inner .. => unused
  | .bridge .. => unused
  | .first a => firstProof (ok a) (one l a)
  | .second a b => secondProof (ok a) (one l a) (two l b)
  | .third a b c => thirdProof (codes a) (two l b) (three l c)
  | .terminal _ _ c => terminalProof (three l c)

def book (ok : ∀ a, Valid (codes a)) : Book charge where
  localAt := localAt ok
  stable := by
    intro l i k x j active
    have keep (t : Stamp) (member : t.root ∈ j.roots) :
        root (l ++ [⟨⟨i,k⟩,x⟩]) t = root l t :=
      congrArg (fun h => Root.mk h t.root) (frozen l x active member)
    cases j with
    | raw | inner | bridge => rfl
    | first a => simp only [localAt,one,keep a (by simp [Context.roots])]; rfl
    | second a b =>
      simp only [localAt,one,two,keep a (by simp [Context.roots]),keep b (by simp [Context.roots])]; rfl
    | third a b c =>
      simp only [localAt,two,three,keep b (by simp [Context.roots]),keep c (by simp [Context.roots])]; rfl
    | terminal a b c => simp only [localAt,three,keep c (by simp [Context.roots])]; rfl

end Ironwood.Online
