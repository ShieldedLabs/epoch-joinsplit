import Rust.Buffers
import Rust.MaskTerminal

/-! Evaluate the production verifier's deferred contribution. The
mask, equality probes and the two RS links use the same final word. -/
noncomputable section
namespace Ironwood.Verifier.Rust.Fold
open Aeneas Aeneas.Std Result WP
open epoch_joinsplit epoch_joinsplit.field.gf128 outer.claim
open Ironwood.Boundary Simulator.Flow Drift.Address
open Drift.Binary
open Draw (post bind_eq_ok)
set_option maxHeartbeats 1500000
set_option maxRecDepth 7000

def pulled (word rs : List F128) (a : ℕ) :=
  MaskRuns.pull (Native.lookup word) (Native.Equality.weight (Native.lookup rs) 13) a

def extras (scalar : F128) (d : Deferred) (a : Cube 7 F128) (l r : Link) :=
  (d.probes.val.map (Native.probeTerm d.folds.val a)).sum +
    Native.linkTerm 9 Review.Protocol.primaryTaps scalar d.folds.val a l + Native.linkTerm 5 Review.Protocol.secondaryTaps scalar d.folds.val a r

private theorem reads {n : ℕ} (s : Slice F128) (len : s.val.length = n) :
    MaskRuns.Values s n (Native.lookup s.val) :=
  ⟨len,fun i hi => by simp [Native.lookup,List.getElem?_eq_getElem hi]⟩

theorem terminal {scalar : F128} {setup off start d z} (history : History setup off start d z)
    {key : outer.Key} (config : Stage.Configured key) (prepared : MaskRuns.Prepared key.masks)
    {port t vc b alpha} (cross : BridgeProof.Represents port t key.masks vc b alpha)
    {v : Slice F128} {a : Cube 7 F128}
    (word : v.val = List.ofFn (a ∘ (Drift.Coding.index 7).symm))
    {tbl y} (weights : epoch_joinsplit.eq.eq_table_boolean d.folds.deref = ok tbl)
    (run : d.terminal key.encoders scalar vc.mask_weights vc.alpha v tbl.deref = ok y) :
    ∃ l r, d.links.val = [l,r] ∧
      y = alpha * Outer.Equation.dot b.weights (fun i j => pulled v.val d.folds.val (flat i j)) +
        extras scalar d a l r := by
  obtain ⟨size,fit,l,r,links,left,right⟩ := history.buffers
  have path : d.folds.deref.val = d.folds.val := by simp [alloc.vec.Vec.deref]
  have first : Native.StoredLink Outer.First.schedule 9 d.folds.deref.val l := path.symm ▸ left
  have second : Native.StoredLink Outer.Second.schedule 5 d.folds.deref.val r := path.symm ▸ right
  have hw := reads (n := 128) v (by rw [word,List.length_ofFn]; rfl)
  have rs := reads d.folds.deref ((congrArg List.length path).trans size)
  have mask := post weights (MaskRuns.fromFolds hw prepared cross rs)
  unfold Deferred.terminal at run
  obtain ⟨ca,ea,run⟩ := bind_eq_ok run
  obtain ⟨cb,eb,run⟩ := bind_eq_ok run
  have pa : Stage.Prepared Outer.First.schedule 4 Commitment.LaneCodec.first ca :=
    by simpa only [show (0#usize).val = 0 by rfl,Stage.atIndex] using config 0#usize (by decide) _ ea
  have pb : Stage.Prepared Outer.Second.schedule 4 Commitment.LaneCodec.second cb :=
    by simpa only [show (1#usize).val = 1 by rfl,Stage.atIndex] using config 1#usize (by decide) _ eb
  have count : d.links.len = 2#usize := UScalar.eq_of_val_eq
    (show d.links.val.length = 2 by rw [links]; rfl)
  simp only [count,massert,ite_true,bind_ok] at run
  refine ⟨l,r,links,?_⟩
  apply post run
  apply spec_bind mask
  rintro _ rfl
  rw [Native.mul_ok,bind_ok]
  apply spec_bind (Native.probes d v a word fit)
  rintro _ rfl
  rw [Native.xor_eq,bind_ok]
  have len : d.links.val.length = 2 := by rw [links]; rfl
  step as ⟨i,hi⟩
  have head : i = l := by simp [hi,links]
  rw [head]
  apply spec_bind (Native.StoredLink.value pa.2 (by decide) rfl pa.1.queries (by decide) (by decide)
    (Native.primary_tapped pa) scalar v a word _ first)
  rintro _ rfl
  rw [Native.xor_eq,bind_ok]
  step as ⟨j,hj⟩
  have next : j = r := by simp [hj,links]
  rw [next]
  apply spec_bind (Native.StoredLink.value pb.2 (by decide) rfl pb.1.queries (by decide) (by decide)
    (Native.secondary_tapped pb) scalar v a word _ second)
  rintro _ rfl
  rw [Native.xor_eq,spec_ok,cross.coefficient]
  simp only [path,extras,pulled,add_assoc]

end Ironwood.Verifier.Rust.Fold
