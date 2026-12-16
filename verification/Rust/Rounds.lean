import Rust.RoundOrder

/-! Keep the remaining ciphertexts and evaluation coordinates aligned
with the Rust index. A failed filter stops at the same raw history. -/
noncomputable section
namespace Ironwood.Verifier.Rust.Driver
open Aeneas Aeneas.Std Result ControlFlow WP epoch_joinsplit.transcript epoch_joinsplit.field.gf128
open epoch_joinsplit.inner epoch_joinsplit.inner.replay
open Ironwood.Boundary Ironwood.Boundary.Channel
open Ironwood.Boundary.Simulator Ironwood.Boundary.Simulator.Flow
open Ironwood.Security (Game Digest)
open DriftLab (Messages)
set_option maxHeartbeats 680000
set_option maxRecDepth 6000


open scoped Classical
open epoch_joinsplit.sumcheck

def pairOf (p : RoundPoly) := (p.g1,p.g2)

variable (f : Channel.Table) (proof : InnerProof) (pow : InnerPowConfig) (ns : Tagged.Nonces)
    (next : Series) (y : Slice F128)

def RoundChecked (z : Fin 21 → F128) (xs : List F128) : Prop :=
  xs.length = 21 ∧ ∀ j : Fin 21, xs[j.val]? ≠ some (1 + z j)

def InRound (target : Speculation.RawLog × Bool) (t : Live) (xs : FieldTrial.Output) (i : Usize) :=
  Valid f t ∧ xs.val.length = i.val ∧
    (∀ j, j < i.val → xs.val[j]? ≠ y.val[j]?.map (1 + ·)) ∧
    ∃ (m : ℕ) (msg : Sequence.Msg m) (z : Fin m → F128),
    i.val + m = 21 ∧ (proof.cts.sumcheck.val.drop i.val).map pairOf = flatten m msg ∧
    y.val.drop i.val = List.ofFn z ∧
    play f (Tagged.sc ns m (cv t) msg z (fun d ys =>
      next d (xs.val ++ gather m ys))) t = target

attribute [local irreducible] Tagged.sc Tagged.game play methods

theorem rounds_checked (work : pow.sumcheck_pow_bits = 6#u32)
    (nonces : proof.nonces.sumcheck_nonces.val.map UScalar.val =
      List.ofFn fun j : Fin 21 => (ns (20-j.val)).toNat)
    {t : Live} (valid : Valid f t) (msg : Sequence.Msg 21)
    (data : proof.cts.sumcheck.val.map pairOf = flatten 21 msg)
    (z : Fin 21 → F128) (coords : y.val = List.ofFn z) :
    let target := play f (Tagged.sc ns 21 (cv t) msg z fun d ys => next d (gather 21 ys)) t
    verify_rounds (methods f) proof pow y t ⦃ r =>
      Returns f (·.val) next target r ∧
      ∀ v, r.1 = .Ok v → RoundChecked z v.val ⦄ := by
  intro target
  have len : y.val.length = 21 := by rw [coords,List.length_ofFn]
  have hn := congrArg List.length nonces
  rw [List.length_map,List.length_ofFn] at hn
  have total {m : ℕ} (w : Sequence.Msg m) : (flatten m w).length = m := by
    induction m with
    | zero => rfl
    | succ m ih => change (_ :: flatten m w.2).length = _; rw [List.length_cons,ih]
  have hm := congrArg List.length data
  rw [List.length_map,total] at hm
  unfold verify_rounds verify_rounds_loop
  apply loop.spec_decr_nat (fun p => 21 - p.2.2.val)
    (fun p => InRound f proof ns next y target p.1 p.2.1 p.2.2)
  · rintro ⟨ch,xs,i⟩ ⟨ok,size,checked,m,v,u,rem,rest,point,same⟩
    dsimp only at ok size checked rem rest point same
    simp only [verify_rounds_loop.body,work]
    cases m with
    | zero =>
      have last : i.val = 21 := by omega
      rw [ite_eq_right (show ¬ i < Slice.len y by scalar_tac)]
      apply (WP.spec_ok _).mpr
      refine ⟨⟨ok,?_⟩,?_⟩
      · simp only [Tagged.sc,gather,List.append_nil] at same
        exact same
      · intro w hw
        obtain rfl := core.result.Result.Ok.inj hw
        refine ⟨size.trans last,fun j => ?_⟩
        have hj := checked j.val (by rw [last]; exact j.isLt)
        rw [coords,List.getElem?_ofFn,dite_eq_left j.isLt] at hj
        exact hj
    | succ m =>
      have lt : i.val < 21 := by omega
      rw [ite_eq_left (show i < Slice.len y by scalar_tac)]
      step as ⟨p,hp⟩
      step as ⟨nonce,hno⟩
      step as ⟨a,ha⟩
      have eq : nonce.val = (ns m).toNat := by
        rw [hno,get_nonce (n := 21) nonces lt,show 21-1-i.val = m by omega]
      rw [List.drop_eq_getElem_cons (l := proof.cts.sumcheck.val) (i := i.val) (by omega),
        List.map_cons,flatten] at rest
      obtain ⟨msgEq,tail⟩ := List.cons.inj rest
      rw [List.drop_eq_getElem_cons (l := y.val) (i := i.val) (by omega),List.ofFn_succ] at point
      obtain ⟨front,back⟩ := List.cons.inj point
      rw [Tagged.sc,← msgEq,← hp,← front,← ha] at same
      let k : Then := fun d r => Tagged.sc ns m d v.2 (Fin.tail u) fun out ys =>
        next out (xs.val ++ gather (m+1) (Function.update ys m r))
      simp only [F128.ONE,bind_ok,Native.xor_eq]
      step as ⟨s,hs⟩
      have small : s.val.length ≤ 3 := by simp [hs,Array.val_to_slice,Array.make_val]
      rw [← Std.bind_assoc (f := fun b =>
        (methods f).verify_and_sample_filtered (avoid f) b nonce 6#u32 (1+a))]
      apply WP.spec_bind (filtered f (.step m) rfl (avoid f) (1+a) (fun x => decide (x ≠ 1+a))
        k (fun x => avoid_eq f x _) ok s (InnerDraw.room f (cv ch) s.val small) eq)
      rintro ⟨r,out⟩ info
      have inputs : s.val = [p.g1,p.g2] := by simp [hs,Array.val_to_slice,Array.make_val]
      unfold one at info
      simp only [inputs,decide_eq_true_eq,k] at info
      cases r with
      | Err e =>
        simp [core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          InnerError.Insts.CoreConvertFromChannelError.from,Returns]
        exact info.trans same
      | Ok r =>
        obtain ⟨valid',ne,cont⟩ := info
        simp only [core.result.Result.Insts.CoreOpsTry.branch]
        step*
        refine ⟨⟨valid',?_,?_,m,v.2,Fin.tail u,by omega,?_,?_,?_⟩,by omega⟩
        · rw [xs1_post,List.length_append,List.length_singleton]; omega
        · intro j hj
          rw [i2_post] at hj
          rw [xs1_post]
          rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
          · rw [List.getElem?_append_left (by omega)]
            exact checked j hlt
          · rw [List.getElem?_append_right (by omega),show i.val - xs.val.length = 0 by omega,
              List.getElem?_cons_zero,List.getElem?_eq_getElem (by omega),← ha,Option.map_some]
            exact fun h => (of_decide_eq_true ne) (Option.some.inj h)
        · rw [i2_post]; exact tail
        · rw [i2_post]; exact back
        · rw [xs1_post]
          simp only [gather_step,List.append_assoc,List.singleton_append] at cont same ⊢
          exact cont.trans same
  · exact ⟨valid,rfl,fun _ h => absurd h (Nat.not_lt_zero _),21,msg,z,rfl,data,coords,rfl⟩

theorem rounds (work : pow.sumcheck_pow_bits = 6#u32)
    (nonces : proof.nonces.sumcheck_nonces.val.map UScalar.val =
      List.ofFn fun j : Fin 21 => (ns (20-j.val)).toNat)
    {t : Live} (valid : Valid f t) (msg : Sequence.Msg 21)
    (data : proof.cts.sumcheck.val.map pairOf = flatten 21 msg)
    (z : Fin 21 → F128) (coords : y.val = List.ofFn z) :
    let target := play f (Tagged.sc ns 21 (cv t) msg z fun d ys => next d (gather 21 ys)) t
    verify_rounds (methods f) proof pow y t ⦃ r => Returns f (·.val) next target r ⦄ :=
  WP.spec_mono (rounds_checked f proof pow ns next y work nonces valid msg data z coords)
    (fun _ h => h.1)

end Ironwood.Verifier.Rust.Driver
