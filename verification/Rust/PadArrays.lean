import Rust.PadSum

noncomputable section
namespace Ironwood.Verifier.Rust.PadSum
open Aeneas Aeneas.Std Result ControlFlow WP
open epoch_joinsplit epoch_joinsplit.field.gf128 composition.bridge Batched
open Ironwood.Composition
open Native (Represents mac)
set_option maxHeartbeats 950000
set_option maxRecDepth 6400

variable {h eq : Slice F128} {e mask : Usize} {v : Word}
    (read : Reads h eq e mask v) {s : UnredAcc} {z : F128}

def terms (v : Word) (ps : List Slot) (ws : List F128) :=
  List.zipWith (fun p w => w * get v p) ps ws

private theorem addr {a : List Usize} {ps : List Slot}
    (loc : a.map UScalar.val = ps.map address) {i : ℕ} (hi : i < a.length) (hp : i < ps.length) :
    a[i].val = address ps[i] := by
  have hx := congrArg (fun xs => xs[i]?) loc
  simpa [List.getElem?_map,List.getElem?_eq_getElem hi,List.getElem?_eq_getElem hp] using hx

private def singles {n : Usize} (a : Std.Array Usize n) (ws : Std.Array F128 n)
    (h eq : Slice F128) (e mask : Usize) : Body := fun acc i => do
  if i < n then
    let w ← ws.index_usize i
    let j ← a.index_usize i
    let x ← folded_at h eq e mask j
    let b ← acc.mac w x
    let k ← i + 1#usize
    ok (cont (b,k))
  else ok (done acc)

include read in
private theorem each {n : Usize} (a : Std.Array Usize n) (ws : Std.Array F128 n)
    {ps : List Slot} (loc : a.val.map UScalar.val = ps.map address) (init : Represents s z) :
    loop (fun (b,i) => singles a ws h eq e mask b i) (s,0#usize)
      ⦃ y => Represents y (z + (terms v ps ws.val).sum) ⦄ := by
  have size : ps.length = n.val := by simpa using (congrArg List.length loc).symm
  have len : (terms v ps ws.val).length = n.val := by simp [terms,size]
  apply sum_loop _ _ init
  · intro acc i x inv hi
    have lt : i < n := hi.trans_eq len
    rw [singles,ite_eq_left lt]
    step as ⟨w,hw⟩
    step as ⟨j,hj⟩
    have hp : i.val < ps.length := by omega
    apply spec_bind (read.atSlot j ps[i.val] (by rw [hj]; exact addr loc _ hp))
    rintro _ rfl
    step with mac inv w (get v ps[i.val])
    step
    simp only [terms,List.getElem_zipWith,← hw]
    exact ⟨by omega,by assumption⟩
  · intro acc i stop
    have ge : ¬ i < n := by scalar_tac
    rw [singles,ite_eq_right ge]

include read in
theorem helpers (a : Std.Array Usize 3#usize) (ws : Std.Array F128 3#usize)
    {ps : List Slot} (loc : a.val.map UScalar.val = ps.map address) (init : Represents s z) :
    eval_pads_and_helpers_loop1 a h eq e mask s ws 0#usize
      ⦃ y => Represents y (z + (terms v ps ws.val).sum) ⦄ :=
  each read a ws loc init

private theorem fixed {m : Result Usize} {n : Usize} (h : m ⦃ x => x.val = n.val ⦄) :
    m = ok n := by
  cases m with
  | ret x =>
    rw [spec_ok] at h
    rw [UScalar.eq_of_val_eq h]
  | vis => simp at h
  | div => simp at h

include read in
theorem skip (a : Std.Array Usize 63#usize) (ws : Std.Array F128 63#usize)
    {ps : List Slot} (loc : a.val.map UScalar.val = ps.map address) (init : Represents s z) :
    eval_pads_and_helpers_loop2 a h eq e mask s ws 0#usize
      ⦃ y => Represents y (z + (terms v ps ws.val).sum) ⦄ := by
  have same : eval_pads_and_helpers_loop2.body a h eq e mask ws = singles a ws h eq e mask := by
    funext acc i
    have lanes : inner.skip.SKIP_LANES = ok 64#usize := by
      rw [inner.skip.SKIP_LANES,inner.skip.SKIP_BITS]
      exact fixed (Native.powerOfTwo _ (by decide))
    have sub : 64#usize - 1#usize = ok 63#usize := by
      apply fixed
      step; scalar_tac
    rw [eval_pads_and_helpers_loop2.body,lanes,bind_ok,sub,bind_ok]
    rfl
  simp only [eval_pads_and_helpers_loop2,same]
  exact each read a ws loc init

def switchWeights (f : F128) (rho roots : List F128) :=
  List.zipWith (fun r t => r + f*t) rho roots

include read in
theorem switches (f : F128) (a : Std.Array Usize 7#usize) (rho roots : Std.Array F128 7#usize)
    {ps : List Slot} (loc : a.val.map UScalar.val = ps.map address) (init : Represents s z) :
    eval_pads_and_helpers_loop0 f a h eq e mask s rho roots 0#usize
      ⦃ y => Represents y (z + (terms v ps (switchWeights f rho.val roots.val)).sum) ⦄ := by
  have size : ps.length = 7 := by simpa using (congrArg List.length loc).symm
  have len : (terms v ps (switchWeights f rho.val roots.val)).length = 7 := by
    simp [terms,switchWeights,size]
  apply sum_loop (eval_pads_and_helpers_loop0.body f a h eq e mask rho roots) _ init
  · intro acc i x inv hi
    have lt : i < inner.FROB_ROUNDS := by rw [inner.FROB_ROUNDS]; exact hi.trans_eq len
    rw [eval_pads_and_helpers_loop0.body,ite_eq_left lt]
    step as ⟨w,hw⟩
    step as ⟨t,ht⟩
    rw [Native.mul_ok,bind_ok,Native.xor_eq,bind_ok]
    step as ⟨j,hj⟩
    have hp : i.val < ps.length := by omega
    apply spec_bind (read.atSlot j ps[i.val] (by rw [hj]; exact addr loc _ hp))
    rintro _ rfl
    step with mac inv (w+f*t) (get v ps[i.val])
    step
    simp only [terms,switchWeights,List.getElem_zipWith,← hw,← ht]
    exact ⟨by omega,by assumption⟩
  · intro acc i stop
    have ge : ¬ i < inner.FROB_ROUNDS := by rw [inner.FROB_ROUNDS]; scalar_tac
    rw [eval_pads_and_helpers_loop0.body,ite_eq_right ge]

def pairs (v : Word) (ps : List (Slot × Slot)) (ws : List (F128 × F128)) :=
  List.zipWith (fun p w => w.1 * get v p.1 + w.2 * get v p.2) ps ws

include read in
theorem rounds (a : alloc.vec.Vec (Usize × Usize)) (ws : alloc.vec.Vec (F128 × F128))
    {ps : List (Slot × Slot)} (loc : a.val.map (Prod.map UScalar.val UScalar.val) =
      ps.map (Prod.map address address)) (same : a.len = ws.len) (init : Represents s z) :
    eval_pads_and_helpers_loop3 a h eq e mask s ws 0#usize
      ⦃ y => Represents y (z + (pairs v ps ws.val).sum) ⦄ := by
  have size : ps.length = a.val.length := by simpa using (congrArg List.length loc).symm
  have width : ws.val.length = a.val.length := congrArg UScalar.val same.symm
  have len : (pairs v ps ws.val).length = a.val.length := by simp [pairs,size,width]
  apply sum_loop (eval_pads_and_helpers_loop3.body a h eq e mask ws) _ init
  · intro acc i x inv hi
    have lt : i < a.len := hi.trans_eq len
    have ha : i.val < a.val.length := lt
    have hw : i.val < ws.val.length := by omega
    have hp : i.val < ps.length := by omega
    have entry := congrArg (fun xs => xs[i.val]?) loc
    simp only [List.getElem?_map,List.getElem?_eq_getElem ha,List.getElem?_eq_getElem hp,
      Option.map_some,Option.some.injEq,Prod.map,Prod.mk.injEq] at entry
    rw [eval_pads_and_helpers_loop3.body,ite_eq_left lt,alloc.vec.Vec.index_slice_index]
    step as ⟨p,q,hr⟩
    step as ⟨u,t,hws⟩
    rw [← hr] at entry
    apply spec_bind (read.atSlot _ _ entry.1)
    rintro _ rfl
    apply spec_bind (mac inv _ _)
    intro b hb
    apply spec_bind (read.atSlot _ _ entry.2)
    rintro _ rfl
    apply spec_bind (mac hb _ _)
    intro c hc
    step
    simp only [pairs,List.getElem_zipWith,← hws,← add_assoc]
    exact ⟨by omega,hc⟩
  · intro acc i stop
    have ge : ¬ i < a.len := not_lt.mpr (show a.val.length ≤ i.val by omega)
    rw [eval_pads_and_helpers_loop3.body,ite_eq_right ge]

end Ironwood.Verifier.Rust.PadSum
