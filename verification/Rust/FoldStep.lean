import Rust.FoldCalls
import Rust.Mix

/-! The terminal stage exit keeps the unbatched fresh equations.
At every earlier step the target already includes the new batch. -/
noncomputable section
namespace Ironwood.Verifier.Rust.Fold
open Aeneas Aeneas.Std Result
open epoch_joinsplit epoch_joinsplit.field.gf128 outer.claim
open DriftLab Folding
open Anchors (Values)
open Draw (post)
set_option maxHeartbeats 1300000
set_option maxRecDepth 6500

variable {s : Shape} {n : ℕ}

def Exit (a : Buffer) (x : State F128 s 0) :=
  ∃ b c : Slice outer.probes.Evaluation,
    a.val = b.val ++ c.val ∧ All b x.anchors ∧ All c x.fresh

/-- The prover moves the public prefix to the right-hand side. Rust
defers it until terminal evaluation. Each fold multiplies the difference
by the new challenge, including a possible zero. -/
def correction (offset : F128) (d : Deferred) := offset * d.folds.val.prod

def Updated (offset : F128) (d out : Deferred) (next : Buffer) : (j : ℕ) → State F128 s j → Prop
  | 0,x => out.target = x.ordinary.target + correction offset out ∧ out.probes = d.probes ∧ Exit next x
  | _+1,x => out.target = x.ready.target + correction offset out ∧ All next.slice x.anchors ∧
      ∃ v : Buffer, All v.slice x.fresh ∧
        out.probes.val = d.probes.val ++ v.val.zip (List.ofFn x.weights)

private theorem first {v : Values} {x : F128} {xs : List F128} (h : v.val = x :: xs)
    {y : F128} (read : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice F128)
      v 0#usize = ok y) : y = x := by
  rw [alloc.vec.Vec.index_slice_index] at read
  have eq := post read (alloc.vec.Vec.index_usize_spec v _ (by simp [h]))
  simpa [h] using eq

private theorem tail {v : Values} {k : Usize} {xs : Slice F128}
    (h : k.val ≤ v.val.length)
    (read : alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice F128)
      v ⟨k⟩ = ok xs) : xs.val = v.val.drop k.val :=
  (post read (alloc.vec.Vec.index_RangeFrom_spec v ⟨k⟩ h)).1

theorem step_eq {d out : Deferred} {a next : Buffer}
    {header answers coins : Values} {points : alloc.vec.Vec Values}
    (x : State F128 s (n+1)) (h : Outer.Wire.Header F128 s) (p : Points F128 s n)
    (e : Reply F128 s n) (z : Coins F128 s n)
    {offset : F128} (t : d.target = x.ready.target + correction offset d) (input : All a.slice x.anchors)
    (room : d.folds.val.length < Usize.max)
    (fit : d.probes.val.length + s.fresh n ≤ Usize.max)
    (data : header.val = Wire.headerData h)
    (coords : points.val.map alloc.vec.Vec.val = List.ofFn (fun i => Wire.coordinates (p i)))
    (fields : answers.val = pairs e) (draw : coins.val = Wire.coefficients (s := s) (n := n) z)
    (run : Updates (decide (n = 0)) d a header points answers coins out next) :
    z.2.1 ≠ 1 ∧ out.folds.val = d.folds.val ++ [z.2.1] ∧ out.links = d.links ∧
    Updated offset d out next n (advance x h.packet p e z) := by
  obtain ⟨r,slopes,projected,lo,hi,y,folds,v,scalar,ne,get,proj,one,two,eval,push,make,last⟩ := run
  have hr : r = z.2.1 := by
    cases n with
    | zero => exact first (draw.trans (Wire.final_coefficients z)) scalar
    | succ n => exact first (draw.trans (Wire.next_coefficients z)) scalar
  subst r
  have hl : lo = h.constant := first data one
  have hh : hi = h.quadratic := by
    rw [alloc.vec.Vec.index_slice_index] at two
    have eq := post two (alloc.vec.Vec.index_usize_spec header _
      (by simp [data,Wire.headerData]))
    simpa [data,Wire.headerData] using eq
  subst lo hi
  let b := advance x h.packet p e z
  have value : y = b.ordinary.target + correction offset d * z.2.1 := by
    rw [t,target (n := n) ⟨h,e,0⟩] at eval
    rw [← Result.ok_injective eval]
    change h.packet.1.atPoint _ _ = h.packet.1.atPoint x.ready.target _ + _
    simp only [Binary.Sum.Cubic.atPoint]
    ring
  have ds : slopes.val = List.ofFn h.slopes := by
    rw [tail (by simp [data,Wire.headerData]) get,data]
    rfl
  have packed := post proj (project _ _ input _ _ _ ds)
  have inherited : All projected b.anchors := packed
  have added := post make (fresh _ _ _ p e coords (by
    simpa only [alloc.vec.Vec.deref,Slice.from_val] using fields))
  have more : All v.slice b.fresh := added
  have path := post push (alloc.vec.Vec.push_spec _ _ room)
  have adjust (b : Deferred) (eq : b.folds = folds) :
      correction offset b = correction offset d * z.2.1 := by
    simp [correction,eq,path,mul_assoc]
  refine ⟨ne,?_⟩
  cases n with
  | zero =>
    obtain ⟨rfl,rest,append⟩ := last
    unfold alloc.vec.Vec.append at append
    split at append
    · cases Result.ok_injective append
      refine ⟨path,rfl,?_,rfl,projected,v.slice,by rw [alloc.vec.Vec.from_val]; rfl,inherited,more⟩
      rw [adjust _ rfl]
      exact value
    · simp at append
  | succ n =>
    obtain ⟨same,w,read,mixed⟩ := last
    rw [Wire.next_coefficients] at draw
    have ws : w.val = List.ofFn z.2.2 := by
      rw [tail (by simp [draw]) read,draw]
      rfl
    let ordinary := { b.ordinary with target := y }
    obtain ⟨eq,keep,links,probes⟩ := post mixed
      (mix _ ordinary _ _ b.fresh z.2.2 rfl more ws fit)
    rw [ws] at probes
    refine ⟨by rw [keep]; exact path,links,?_,same.symm ▸ inherited,v,more,probes⟩
    rw [eq,adjust _ keep]
    change y + _ = (b.ordinary.batch b.fresh z.2.2).target + _
    rw [value,add_right_comm]
    rfl

end Ironwood.Verifier.Rust.Fold
