import Boundary.Compression.Live

/-! Successful raw filters and admissible ideal replies coincide. The
sumcheck exclusions are functions of the public packet point alone. -/
noncomputable section
namespace Ironwood.Boundary.Simulator.Flow
open Drift Security FieldStream Ironwood.Composition Ironwood.Inner Ironwood.Privacy
open scoped Classical
set_option maxHeartbeats 180000
set_option maxRecDepth 5500

variable {g : Context} {b : Block} {t : InnerTape} {n : ℕ}

structure Accepted (g : Context) (b : Block) (st : Stage) (x : Fin st.count → GF128) : Prop where
  log : Logged g b st.more
  legal : (label b).2 ≠ 0xffffffffffffffff
  work : (Verifier.Query.eight (g.table (key b 0)) 7).val < 2^(64-st.bits)
  fields : (st.coins g.table b).2 = x

theorem Accepted.zero {st : Stage} {x : Fin st.count → GF128} (ok : Accepted g b st x) :
    (st.coins g.table b).1.val = 0 := (divide_zero st.fits (Verifier.Query.eight (g.table (key b 0)) 7)).mpr ok.work

private theorem projected {P : GF128 → Prop} {x : Option {z // P z}} {y : {z // P z}}
    (h : x.map Subtype.val = some y.val) : x = some y := by
  obtain ⟨z,rfl,eq⟩ := Option.map_eq_some_iff.mp h
  exact congrArg some (Subtype.ext eq)

theorem Accepted.skip (ok : Accepted g b .skip (fun _ => t.skip.val))
    (u : Pads → LaneSkip.Request Unit GF128 21) :
    Pass t g.table b (fun w => .skip (u w)) := by
  refine ⟨ok.legal,fun _ => ?_⟩
  let c := Stage.coins .skip g.table b
  change Attempts.decode (c.1,skipClass (c.2 (0 : Fin 1))) = some t.skip
  apply projected
  refine (skip_decoded c.1 (c.2 (0 : Fin 1))).trans ?_
  erw [show c.2 = _ from ok.fields]
  exact ite_eq_left ⟨ok.zero,t.skip.property⟩

theorem Accepted.step {y : GF128}
    (ok : Accepted g b (.step n) (fun _ => (t.step n y).val))
    (u : Pads → Sumcheck.Request (Ironwood.BinaryR1CS.Input Unit GF128 21 × GF128) GF128 21 n)
    (same : ∀ w, (u w).1.y 0 = y) :
    Pass t g.table b (fun w => .step n (u w)) := by
  refine ⟨ok.legal,fun w => ?_⟩
  let c := Stage.coins (.step n) g.table b
  change Attempts.decode (c.1,stepClass ((u w).1.y 0) (c.2 (0 : Fin 1))) =
    some (t.step n ((u w).1.y 0))
  rw [same w]
  apply projected
  refine (step_decoded c.1 y (c.2 (0 : Fin 1))).trans ?_
  erw [show c.2 = _ from ok.fields]
  exact ite_eq_left ⟨ok.zero,(SC.filter ..).mp (t.step n y).property⟩

theorem Accepted.mix (ok : Accepted g b .mix t.mix)
    (x : Pads → Ironwood.BinaryR1CS.Terminal Unit GF128 21) (m : Pads → GF128 × GF128) :
    Pass t g.table b (fun w => .mix (x w) (m w)) := by
  refine ⟨ok.legal,fun _ => ?_⟩
  let c := Stage.coins .mix g.table b
  change (if c.1.val = 0 then some c.2 else none) = some t.mix
  exact (ite_eq_left ok.zero).trans (congrArg some ok.fields)

theorem Accepted.frob (ok : Accepted g b (.frob n) (fun _ => t.frob n))
    (x : Pads → Sequence.FState (n+1)) (m : Pads → GF128) :
    Pass t g.table b (fun w => .frob n (x w) (m w)) := by
  refine ⟨ok.legal,fun _ => ?_⟩
  let c := Stage.coins (.frob n) g.table b
  change (if c.1.val = 0 then some (c.2 (0 : Fin 1)) else none) = some (t.frob n)
  exact (ite_eq_left ok.zero).trans (congrArg some (congrFun ok.fields (0 : Fin 1)))

end Ironwood.Boundary.Simulator.Flow
