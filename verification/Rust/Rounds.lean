import Rust.RoundOrder
import Rust.ScalarDraw

/-! Match each successful invocation of the sumcheck loop to a raw
game step, including its ciphertext pair, nonce, filter and output. -/
noncomputable section
namespace Ironwood.Verifier.Rust.Driver
open Aeneas Aeneas.Std Result ControlFlow WP
open epoch_joinsplit.transcript epoch_joinsplit.field.gf128 epoch_joinsplit.sumcheck
open epoch_joinsplit.inner epoch_joinsplit.inner.replay
open Ironwood.Boundary Simulator Simulator.Flow
open Ironwood.Security (Digest)
open First (methods)
open Draw (bind_eq_ok post)
open EntryCodec (Live)
open InnerDraw (Clean play)
open Anchors (Values)
open scoped Classical
set_option maxHeartbeats 1600000
set_option maxRecDepth 6000

def pairOf (p : RoundPoly) := (p.g1,p.g2)

attribute [local irreducible] Tagged.sc Tagged.game play

variable (f : Channel.Table) (proof : InnerProof) (pow : InnerPowConfig) (ns : Tagged.Nonces)
    (y : Slice F128) (work : pow.sumcheck_pow_bits = 6#u32)
    (nonces : proof.nonces.sumcheck_nonces.val.map UScalar.val =
      List.ofFn fun j : Fin 21 => (ns (20-j.val)).toNat)

include work nonces in
private theorem loop_eq (len : y.val.length = 21) (size : proof.cts.sumcheck.val.length = 21)
    (m : ℕ) (msg : Sequence.Msg m) (z : Fin m → F128)
    (i : Usize) (rem : i.val + m = 21)
    (data : (proof.cts.sumcheck.val.drop i.val).map pairOf = flatten m msg)
    (coords : y.val.drop i.val = List.ofFn z)
    {cv : Digest} {c after : Live} (clean : Clean cv c)
    {xs out : Values} (start : xs.val.length = i.val)
    (run : verify_rounds_loop (methods f) proof pow y c xs i = ok (.Ok out,after)) :
    ∃ d ys, out.val = xs.val ++ points m z ys ∧ Clean d after ∧
      ∀ (next : Tagged.Then) l, Sampling.Consistent f l →
        play f l c (Tagged.sc ns m cv msg z next) = play f l after (next d ys) := by
  induction m generalizing i cv c xs with
  | zero =>
    unfold verify_rounds_loop at run
    rw [unroll] at run
    simp only [verify_rounds_loop.body,ite_eq_right (show ¬ i < Slice.len y by scalar_tac),
      bind_ok] at run
    cases Result.ok_injective run
    exact ⟨cv,fun _ => 0,by simp [points],clean,fun _ _ _ => by rw [Tagged.sc]⟩
  | succ m ih =>
    have hn := congrArg List.length nonces
    rw [List.length_map,List.length_ofFn] at hn
    have lt : i.val < 21 := by omega
    unfold verify_rounds_loop at run
    rw [unroll] at run
    obtain ⟨branch,h,run⟩ := bind_eq_ok run
    simp only [verify_rounds_loop.body,ite_eq_left (show i < Slice.len y by scalar_tac),
      F128.ONE,bind_ok,Native.xor_eq,work] at h
    obtain ⟨p,hp,h⟩ := bind_eq_ok h
    obtain ⟨nonce,hno,h⟩ := bind_eq_ok h
    obtain ⟨a,ha,h⟩ := bind_eq_ok h
    have poly : p = proof.cts.sumcheck.val[i.val] := post
      (P := fun t => t = proof.cts.sumcheck.val[i.val]) hp (by step; assumption)
    have no : nonce = proof.nonces.sumcheck_nonces.val[i.val] := post
      (P := fun t => t = proof.nonces.sumcheck_nonces.val[i.val]) hno (by step; assumption)
    have coord : a = y.val[i.val] := post (P := fun t => t = y.val[i.val]) ha (by step; assumption)
    have eq : nonce.val = (ns m).toNat := by
      rw [no,get_nonce (n := 21) nonces lt,show 21-1-i.val = m by omega]
    rw [List.drop_eq_getElem_cons (l := proof.cts.sumcheck.val) (i := i.val) (by omega),
      List.map_cons,flatten,← poly] at data
    obtain ⟨msgEq,tail⟩ := List.cons.inj data
    rw [List.drop_eq_getElem_cons (l := y.val) (i := i.val) (by omega),List.ofFn_succ,← coord] at coords
    obtain ⟨front,back⟩ := List.cons.inj coords
    obtain ⟨s,hs,h⟩ := bind_eq_ok h
    have inputs : s.val = [p.g1,p.g2] := by
      have val := post (P := fun t => t = (Aeneas.Std.Array.make 2#usize [p.g1,p.g2]).to_slice)
        hs (by step; assumption)
      simp [val,Array.val_to_slice,Array.make_val]
    obtain ⟨mid,obs,h⟩ := bind_eq_ok h
    obtain ⟨⟨r,ch⟩,trial,h⟩ := bind_eq_ok h
    cases r with
    | Err err =>
      simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        InnerError.Insts.CoreConvertFromChannelError.from] at h
      subst branch
      cases Result.ok_injective run
    | Ok x =>
      obtain ⟨accepted,d,ys,hx,kept,replay⟩ := InnerDraw.filtered f clean obs eq (.step m)
        rfl (InnerDraw.room f cv _ (by simp [inputs])) trial
      rw [InnerDraw.avoid_eq] at accepted
      have ne : x ≠ 1 + z 0 := by simpa [front] using accepted
      rw [inputs] at replay
      simp [core.result.Result.Insts.CoreOpsTry.branch] at h
      obtain ⟨ys',pushed,h⟩ := bind_eq_ok h
      obtain ⟨j,add,h⟩ := bind_eq_ok h
      cases Result.ok_injective h
      have pushed' := post pushed (alloc.vec.Vec.push_spec xs x (by scalar_tac))
      have inc : j.val = i.val+1 := post (P := fun t => t.val = i.val+1) add (by step; scalar_tac)
      obtain ⟨e,vs,values,final,rest⟩ := ih msg.2 (Fin.tail z) j (by omega)
        (by rw [inc]; exact tail) (by rw [inc]; exact back) kept
        (xs := ys') (by simp [pushed',inc,start]) run
      refine ⟨e,Function.update vs m x,?_,final,?_⟩
      · simp [values,pushed',points_step _ _ _ _ ne]
      intro next l ok
      erw [Tagged.sc,← msgEq,replay _ _ ok]
      change play f l ch (if ys (0 : Fin 1) ≠ 1 + z 0 then _ else _) = _
      erw [← hx,ite_eq_left ne,rest _ _ ok]

include work nonces in
theorem rounds (msg : Sequence.Msg 21)
    (data : proof.cts.sumcheck.val.map pairOf = flatten 21 msg)
    (z : Fin 21 → F128) (coords : y.val = List.ofFn z)
    {cv : Digest} {c after : Live} (clean : Clean cv c) {out : Values}
    (run : verify_rounds (methods f) proof pow y c = ok (.Ok out,after)) :
    ∃ d ys, out.val = points 21 z ys ∧ Clean d after ∧
      ∀ (next : Tagged.Then) l, Sampling.Consistent f l →
        play f l c (Tagged.sc ns 21 cv msg z next) = play f l after (next d ys) := by
  have len : y.val.length = 21 := by rw [coords,List.length_ofFn]
  have total {m : ℕ} (w : Sequence.Msg m) : (flatten m w).length = m := by
    induction m with
    | zero => rfl
    | succ m ih => change (_ :: flatten m w.2).length = _; rw [List.length_cons,ih]
  have size := congrArg List.length data
  rw [List.length_map,total] at size
  unfold verify_rounds at run
  exact loop_eq f proof pow ns y work nonces len size 21 msg z 0#usize rfl data coords
    clean (xs := alloc.vec.Vec.with_capacity F128 y.len) rfl run

end Ironwood.Verifier.Rust.Driver
