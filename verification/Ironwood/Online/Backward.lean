module
public import Ironwood.Outer.Extract
public import Ironwood.Online.Protocol
public import Ironwood.Commitment.Stability

/-! Extraction from the public exits and the final compression history.
The code-specific work is three scalar error-and-erasure decoders. -/
@[expose] public section
noncomputable section
namespace Ironwood.Online
open DriftLab Binary Outer Outer.Family Inner Commitment
open FiatShamir.Blake3 (Digest)
open Routes (Closed)

variable (s : Setup)

/-- Public data needed in addition to the raw log. The terminal column
includes the 32 coordinates solved by the verifier. -/
structure Exits where
  a : Digest
  b : Digest
  c : Digest
  first : Path GF128 First.shape.depth 0
  second : Path GF128 Second.shape.depth 0
  third : Path GF128 Third.shape.depth 0
  column : Terminal.Column GF128

def Transcript.exits (t : Transcript) (col : Terminal.Column GF128) : Exits :=
  ⟨t.a.root,t.b.root,t.c.root,t.x.path,t.y.path,t.z.path,col⟩

structure Trees where
  first : First.schedule.Word GF128
  second : Second.schedule.Word GF128
  third : Third.schedule.Word GF128

def Exits.trees (z : Exits) (l : History) : Trees :=
  ⟨(⟨l,z.a⟩ : Root).word LaneCodec.first First.logN,
   (⟨l,z.b⟩ : Root).word LaneCodec.second Second.logN,
   (⟨l,z.c⟩ : Root).word LaneCodec.third Third.logN⟩

theorem final_word {α : Type} (h : Log) (safe : Safe LaneCodec.iv (raw h))
    (early : hits h < 1) (a : Stamp) (layout : Layout α) (n : ℕ) :
    (⟨raw h,a.root⟩ : Root).word layout n = (root h a).word layout n := by
  obtain ⟨cut,stable⟩ := fixed h safe early a.root
  funext i
  exact (stable.extract_eq safe cut layout n 0 i.val).symm

def Trees.chain (w : Trees) :=
  RS.chain s.first s.second RS.exitCode w.first w.second w.third

def backward (z : Exits) (w : Trees) : Table GF128 16 4 :=
  (w.chain s).backward (RS.readers s.first s.second RS.exitCode) z.first z.second z.third z.column

theorem backward_eq {t : Transcript} {h : Log} {col w}
    (safe : Safe LaneCodec.iv (raw h)) (early : hits h < 1)
    (exit : Terminal.reconstruct t.z t.last.1 = some col)
    (found : t.extract s h = some w) :
    backward s (t.exits col) ((t.exits col).trees (raw h)) = w := by
  obtain ⟨u,oneBack,entry⟩ := Option.bind_eq_some_iff.mp found
  obtain ⟨v,twoBack,first⟩ := Option.bind_eq_some_iff.mp oneBack
  obtain ⟨y,threeBack,second⟩ := Option.bind_eq_some_iff.mp twoBack
  obtain ⟨z,last,third⟩ := Option.bind_eq_some_iff.mp threeBack
  cases (Option.some.inj (exit.symm.trans last))
  have same := stage_back Closed _ _ entry
  subst w
  have firstRead := Link.through_back Closed (left s h t.a t.b) first
  have secondRead := Link.through_back Closed (right s h t.b t.c) second
  have trees : (t.exits col).trees (raw h) = ⟨one h t.a,two h t.b,three h t.c⟩ := by
    change Trees.mk ((⟨raw h,t.a.root⟩ : Root).word LaneCodec.first First.logN)
      ((⟨raw h,t.b.root⟩ : Root).word LaneCodec.second Second.logN)
      ((⟨raw h,t.c.root⟩ : Root).word LaneCodec.third Third.logN) = _
    rw [final_word h safe early t.a, final_word h safe early t.b, final_word h safe early t.c]
  rw [trees]
  let words : Trees := ⟨one h t.a,two h t.b,three h t.c⟩
  exact (words.chain s).backward_eq _ (RS.implements _ _ _ _ _ _)
    (x := t.x) (y := t.y) (z := t.z) (col := col) (t₁ := u) (t₂ := v) (t₃ := y)
    firstRead secondRead third

end Ironwood.Online
