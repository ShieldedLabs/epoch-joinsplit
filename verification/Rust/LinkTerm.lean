import Rust.Correction
import Rust.Schedule

/-! Read the two suffixes in a retained link. The split skips the
weights already used for probes. The depth skips challenges drawn
before this link entered the running claim. -/
noncomputable section
namespace Ironwood.Verifier.Rust.Native
open Aeneas Aeneas.Std Result WP
open epoch_joinsplit epoch_joinsplit.field.gf128 outer.claim
open Ironwood.Inner Ironwood.Verifier.Arithmetic Drift.Binary
set_option maxHeartbeats 1200000

def baseTerm (n : ℕ) (rs : List F128) (a : Cube 7 F128) (l : Link) :=
  let r (i : Fin n) := lookup (rs.drop l.depth.val) i.val
  let x (pos : Usize) (j : ℕ) := algebraMap GF64 GF128 (Subspace.value j (evalWord pos.val))
  (List.zipWith (fun pos w => w * foldedValue (x pos) r a)
    l.positions.val (l.weights.val.drop l.split.val)).sum

variable {n : ℕ} {s : Outer.Schedule} {rs : List F128} {l : Link}

theorem baseTerm_eq (a : Cube 7 F128) (small : s.logN < 32)
    (r : Fin n → F128) (folds : rs.drop l.depth.val = List.ofFn r)
    (p : Fin s.queries → s.Position)
    (order : l.positions.val = List.ofFn fun j => Positions.index small (p j))
    (w : Fin s.queries → F128)
    (draw : l.weights.val.drop l.split.val = List.ofFn w) :
    baseTerm n rs a l = ∑ i, w i * foldedValue (atPosition (p i)) r a := by
  unfold baseTerm
  have get : (fun i : Fin n => lookup (rs.drop l.depth.val) i.val) = r := by
    funext i; simp [lookup,folds]
  rw [get,order,draw,← List.sum_ofFn]
  dsimp only
  congr 1
  apply List.ext_getElem
  · simp
  intro k hk hg
  rw [List.getElem_zipWith,List.getElem_ofFn,List.getElem_ofFn,List.getElem_ofFn]
  rfl

def linkTerm (n : ℕ) (t : Outer.Shear.Taps s) (z : F128) (rs : List F128) (a : Cube 7 F128) (l : Link) :=
  baseTerm n rs a l + adjustment n t z (rs.drop l.depth.val) a
    (lowSum l.positions.val (l.weights.val.drop l.split.val))

def StoredLink (s : Outer.Schedule) (n : ℕ) (rs : List F128) (l : Link) :=
  l.depth.val + n = rs.length ∧
  ∃ (p : Fin s.queries → s.Position) (small : s.logN < 32) (w : Fin s.queries → F128),
    l.positions.val = List.ofFn (fun j => Positions.index small (p j)) ∧
    l.weights.val.drop l.split.val = List.ofFn w

theorem StoredLink.value {code : outer.encoder.Encoder}
    (table : Table s.shape.m s.logN code.domain) (fits : s.shape.m ≤ s.logN)
    (dim : s.shape.m = n+7) (count : code.shape.queries.val = s.queries)
    (pos : 0 < s.queries) (limit : s.queries ≤ 64) {t : Outer.Shear.Taps s} (taps : Tapped code t) (z : F128)
    (v : Slice F128) (a : Cube 7 F128) (data : v.val = List.ofFn (a ∘ (Drift.Coding.index 7).symm))
    (folds : Slice F128) (h : StoredLink s n folds.val l) :
    l.value code v folds z ⦃ y => y = linkTerm n t z folds.val a l ⦄ := by
  obtain ⟨depth,p,small,w,order,draw⟩ := h
  let r (i : Fin n) := lookup (folds.val.drop l.depth.val) i.val
  have suffix : folds.val.drop l.depth.val = List.ofFn r := by
    apply List.ext_getElem (by rw [List.length_drop,List.length_ofFn]; omega)
    intro i hi hj
    rw [List.getElem_ofFn]
    exact (by simp only [r,lookup,List.getElem?_eq_getElem hi,Option.getD_some])
  have bound : l.split.val ≤ l.weights.val.length := by
    have len := congrArg List.length draw
    rw [List.length_drop,List.length_ofFn] at len
    omega
  rw [dim] at table fits
  unfold outer.claim.Link.value linkTerm
  rw [baseTerm_eq (s := s) a small r suffix p order w draw]
  step as ⟨fs,hf,_⟩
  step as ⟨ws,hw,_⟩
  have ps : l.positions.deref.val = l.positions.val := by simp [alloc.vec.Vec.deref]
  apply spec_bind (folded_sum table small fits v a data fs r (hf.trans suffix) l.positions.deref p
    (ps.trans order) ws w (hw.trans draw))
  rintro _ rfl
  have length : fs.val.length = n := by rw [hf,suffix,List.length_ofFn]
  apply spec_bind (Equality.table fs (lookup fs.val) (by omega)
    (fun i hi => by simp [lookup,List.getElem?_eq_getElem hi]))
  intro eq he
  rw [length,hf] at he
  apply spec_bind (low_sum table small fits (by omega) l.positions.deref p (ps.trans order)
    ws w (hw.trans draw) code.shape.queries (by omega))
  intro low hl
  rw [count,ps,hw] at hl
  exact corrected taps dim v a data _ he hl limit z _

open Review.Protocol
set_option maxHeartbeats 2500000

private theorem result_eq {α : Type} {r : Result α} {a : α} (h : r ⦃ x => x = a ⦄) :
    r = ok a := by
  cases r <;> simp_all

theorem primary_tapped {code : outer.encoder.Encoder}
    (p : Stage.Prepared Outer.First.schedule 4 Commitment.LaneCodec.first code) :
    Tapped code primaryTaps := by
  have id : code.id = 0#u16 := UScalar.eq_of_val_eq (congrArg BitVec.toNat
    (show code.id.bv = 0 from congrArg (fun m => m.stage) p.1.codec))
  have count : code.shape.queries = 56#usize := UScalar.eq_of_val_eq p.1.queries
  refine ⟨⟨56#usize,8#usize,38#usize⟩,?_,rfl,?_⟩
  · unfold outer.shear.Encoder.schedule
    rw [id,count]
    apply result_eq
    simp only [lift,bind_ok]
    step as ⟨idx,hidx⟩
    have hi : idx = 1#usize := by
      apply UScalar.eq_of_val_eq
      rw [hidx,UScalar.cast_val_eq,Nat.mod_eq_of_lt (by scalar_tac)]
      rfl
    subst idx
    step as ⟨next,hn⟩
    subst next
    have depth : (Stage.shapeAt 1).fresh.len.val = 4 := by
      unfold Stage.shapeAt outer.STAGES
      rfl
    apply spec_bind (powerOfTwo (Stage.shapeAt 1).fresh.len (by omega))
    intro width size
    rw [depth] at size
    step as ⟨half,hh⟩
    have halfEq : half = 8#usize := UScalar.eq_of_val_eq (by scalar_tac)
    subst half
    unfold outer.STAGES
    rfl
  intro i k eq
  have hi : i.val < 56 := eq.trans_lt k.isLt
  unfold outer.shear.Taps.source
  simp only
  iterate 8 step
  change _ = 2 * (8 * (38 + k.val / 5) + k.val % 5) + 1
  scalar_tac

theorem secondary_tapped {code : outer.encoder.Encoder}
    (p : Stage.Prepared Outer.Second.schedule 4 Commitment.LaneCodec.second code) :
    Tapped code secondaryTaps := by
  have id : code.id = 1#u16 := UScalar.eq_of_val_eq (congrArg BitVec.toNat
    (show code.id.bv = 1 from congrArg (fun m => m.stage) p.1.codec))
  have count : code.shape.queries = 38#usize := UScalar.eq_of_val_eq p.1.queries
  refine ⟨⟨38#usize,16#usize,11#usize⟩,?_,rfl,?_⟩
  · unfold outer.shear.Encoder.schedule
    rw [id,count]
    apply result_eq
    simp only [lift,bind_ok]
    step as ⟨idx,hidx⟩
    have hi : idx = 2#usize := by
      apply UScalar.eq_of_val_eq
      rw [hidx,UScalar.cast_val_eq,Nat.mod_eq_of_lt (by scalar_tac)]
      rfl
    subst idx
    step as ⟨next,hn⟩
    subst next
    have depth : (Stage.shapeAt 2).fresh.len.val = 5 := by
      unfold Stage.shapeAt outer.STAGES
      rfl
    apply spec_bind (powerOfTwo (Stage.shapeAt 2).fresh.len (by omega))
    intro width size
    rw [depth] at size
    step as ⟨half,hh⟩
    have halfEq : half = 16#usize := UScalar.eq_of_val_eq (by scalar_tac)
    subst half
    unfold outer.STAGES
    rfl
  intro i k eq
  have hi : i.val < 38 := eq.trans_lt k.isLt
  unfold outer.shear.Taps.source
  simp only
  iterate 8 step
  change _ = 2 * (16 * (11 + k.val / 13) + k.val % 13) + 1
  scalar_tac

end Ironwood.Verifier.Rust.Native
