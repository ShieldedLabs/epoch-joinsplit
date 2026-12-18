import Rust.Frontier

/-! A successful Rust prefix determines the exact opening consumed by
`Tree.levels`. The invariant permits arbitrary messages after the opening.
It tracks the full first-answer history, including repeated queries. -/
noncomputable section
namespace Ironwood.Verifier.Rust.OuterMerkle
open Aeneas Aeneas.Std Result ControlFlow WP
open epoch_joinsplit epoch_joinsplit.commitment.merkle.frontier
open Drift Binary
open Ironwood.Security (Key Digest)
open Ironwood.Boundary Simulator Simulator.Flow
open Drift.Frontier
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

private theorem each_parent_fst {A : Type} (fmt : Commitment.Layout A) (f : Channel.Table)
    (ps : List (Pair Digest)) (l₀ : Speculation.RawLog) :
    (Drift.Table.play f (Raw.program (Tree.each (Tree.parent fmt) ps)) l₀).2.map Prod.fst =
      ps.map Prod.fst := by
  induction ps generalizing l₀ with
  | nil => rfl
  | cons p ps ih =>
    simp only [Tree.each]
    rw [Front.chain_play]
    obtain ⟨l₁, y, hy⟩ : ∃ l₁ y, Drift.Table.play f (Raw.program (Tree.parent fmt p)) l₀ = (l₁, y) :=
      ⟨_, _, rfl⟩
    rw [hy]
    dsimp only
    rw [Front.chain_play]
    obtain ⟨l₂, ys, hys⟩ :
        ∃ l₂ ys, Drift.Table.play f (Raw.program (Tree.each (Tree.parent fmt) ps)) l₁ = (l₂, ys) :=
      ⟨_, _, rfl⟩
    rw [hys]
    dsimp only [Drift.Table.play, Raw.program]
    have hy_fst : y.1 = p.1 := by
      unfold Tree.parent Tree.compression at hy
      simp only [Front.chain, Raw.program, Drift.Table.play] at hy
      split at hy <;> exact (congrArg (Prod.fst ∘ Prod.snd) hy).symm
    simp only [List.map_cons, hy_fst, ← ih l₁, hys]

variable {A : Type} (fmt : Commitment.Layout A) (f : Channel.Table)

private def play (n : ℕ) (xs : List (Node Digest)) (ss : List Digest)
    (l : Speculation.RawLog) := Drift.Table.play f (Raw.program (Tree.levels fmt n xs ss)) l

private theorem cut (n : ℕ) (xs ys : List (Node Digest)) (ss tail : List Digest)
    (l m : Speculation.RawLog)
    (pass : (Tree.plan xs ss).2 = some tail)
    (hashed : Drift.Table.play f (Raw.program (Tree.each (Tree.parent fmt) (Tree.plan xs ss).1)) l =
      (m,ys)) :
    ∃ part, ss = part ++ tail ∧
      siblingCount (n+1) (xs.map Prod.fst) = part.length + siblingCount n (ys.map Prod.fst) ∧
      ∀ rest, play fmt f (n+1) xs (part ++ rest) l = play fmt f n ys rest m := by
  let ps := (Tree.plan xs ss).1
  have layer_ok : layer xs ss = some (ps,tail) := by rw [← Tree.plan_eq,Tree.complete,pass]; rfl
  obtain ⟨part,eq,more⟩ := cut_layer layer_ok
  obtain ⟨parents,cost⟩ := shape_layer layer_ok
  have indices := each_parent_fst fmt f (Tree.plan xs ss).1 l
  rw [hashed] at indices
  refine ⟨part,eq,?_,fun rest => ?_⟩
  · rw [eq,List.length_append] at cost
    rw [siblingCount,parents,show ys.map Prod.fst = ps.map Prod.fst from indices]
    omega
  · have next := more rest
    rw [← Tree.plan_eq,Tree.complete,Option.map_eq_some_iff] at next
    obtain ⟨_,pass',he⟩ := next
    obtain ⟨pairs,rfl⟩ := Prod.mk.inj he
    unfold play
    rw [Tree.levels,Front.chain_play,pairs,hashed]
    dsimp only
    rw [pass']

theorem prefix_with_oracle_eq (hiv : fmt.iv = Commitment.LaneCodec.iv)
    (nodes : Slice (Usize × Aeneas.Std.Array U8 32#usize)) (levels : Usize)
    (siblings : Slice (Aeneas.Std.Array U8 32#usize))
    (prior : List Key) {l : Speculation.RawLog} (consistent : Sampling.Consistent f l) :
    let xs := dview nodes nodes.val.length
    let k := siblingCount levels.val (xs.map Prod.fst)
    epoch_joinsplit.commitment.merkle.frontier.prefix
      (Array.Insts.CoreMarkerCopy 32#usize core.marker.CopyU8)
      (ParentOArrayU832.Blanket (Framing.keyOracle f)) nodes levels siblings prior ⦃ out =>
      ∀ d u, out.1 = some (d,u) →
        u.val = k ∧ k ≤ siblings.val.length ∧
        Drift.Table.play f (Raw.program (Tree.levels fmt levels.val xs
          ((siblings.val.take k).map toDigest))) (Channel.log f l prior) =
            (Channel.log f l out.2.2,some (toDigest d)) ⦄ := by
  intro xs k
  unfold epoch_joinsplit.commitment.merkle.frontier.prefix prefix_loop
  apply loop.spec_decr_nat
    (fun (p : Slice (Usize × Aeneas.Std.Array U8 32#usize) × List Key ×
      Usize × Usize × Usize) => levels.val - p.2.2.2.2.val)
    (fun p =>
      let ys := dview p.1 p.2.2.1.val
      let used := p.2.2.2.1.val
      let height := p.2.2.2.2.val
      p.2.2.1.val ≤ p.1.val.length ∧ used ≤ siblings.val.length ∧ height ≤ levels.val ∧
      ∃ pre, siblings.val.map toDigest = pre ++ (siblings.val.drop used).map toDigest ∧
        k = pre.length + siblingCount (levels.val-height) (ys.map Prod.fst) ∧
        ∀ rest, play fmt f levels.val xs (pre ++ rest) (Channel.log f l prior) =
          play fmt f (levels.val-height) ys rest (Channel.log f l p.2.1))
  · rintro ⟨buf,calls,active,used,height⟩ ⟨size,bound,hle,pre,hpre,count,replay⟩
    dsimp only at *
    unfold prefix_loop.body
    by_cases lt : height < levels
    · rw [ite_eq_left lt]
      apply WP.spec_bind (level_with_oracle_eq fmt hiv f buf active siblings used size bound
        calls consistent)
      rintro ⟨opt,buf',calls'⟩ ⟨ys,hashed,result⟩
      dsimp only [uncurry] at hashed result ⊢
      cases opt with
      | none => exact (WP.spec_ok _).mpr (fun _ _ h => nomatch h)
      | some a =>
        rcases a with ⟨next,used'⟩
        obtain ⟨size',_,bound',rfl,pass⟩ := result
        step as ⟨height',hheight⟩
        have sub : levels.val - height.val = (levels.val - height'.val) + 1 := by scalar_tac
        obtain ⟨part,eq,cost,more⟩ := cut fmt f (levels.val-height'.val) _ _ _ _ _ _ pass hashed
        refine ⟨size',bound',by scalar_tac,⟨pre ++ part,?_,?_,fun rest => ?_⟩,by scalar_tac⟩
        · rw [hpre,eq,List.append_assoc]
        · rw [count,sub,cost,List.length_append,Nat.add_assoc]
        · rw [List.append_assoc,replay,sub,more]
    · rw [ite_eq_right lt]
      split
      · rename_i one
        step as ⟨idx,a,ha⟩
        split
        · rename_i zero
          apply (WP.spec_ok _).mpr
          intro d u hu
          obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj hu)
          have h0 : levels.val - height.val = 0 := by scalar_tac
          have h1 : active.val = 1 := congrArg UScalar.val one
          have hd : dview buf active.val = [(0,toDigest a)] := by
            have eq := cons_dview buf size (show 0 < active.val by omega)
            simpa [← ha,zero,show (dview buf active.val).drop 1 = [] from
              List.drop_eq_nil_iff.mpr (by simp [dview,h1])] using eq
          rw [h0,siblingCount,Nat.add_zero] at count
          have len := congrArg List.length hpre
          simp only [List.length_append,List.length_map,List.length_drop] at len
          refine ⟨by omega,by omega,?_⟩
          have exactPre : (siblings.val.take k).map toDigest = pre := by
            rw [List.map_take,hpre,count,List.take_left]
          rw [exactPre]
          specialize replay []
          rw [List.append_nil,h0,hd] at replay
          exact replay
        · exact (WP.spec_ok _).mpr (fun _ _ h => nomatch h)
      · exact (WP.spec_ok _).mpr (fun _ _ h => nomatch h)
  · refine ⟨le_rfl,Nat.zero_le _,Nat.zero_le _,[],?_,?_,?_⟩ <;> simp [Slice.len,k,xs]

end Ironwood.Verifier.Rust.OuterMerkle
