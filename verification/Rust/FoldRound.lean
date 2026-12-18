import Rust.FoldStep

/-! A successful translated fold advances the mathematical verifier by
one round, with the same cursor and completed compression history. -/
noncomputable section
namespace Ironwood.Verifier.Rust.Fold
variable {origin : ByteArray}
open Aeneas Aeneas.Std Result
open epoch_joinsplit epoch_joinsplit.field.gf128 outer.claim
open Ironwood.Boundary Simulator Simulator.Flow
open EntryCodec (Live)
open Drift Folding
set_option maxHeartbeats 1000000
set_option maxRecDepth 6500

structure Parameters (cfg : outer.protocol.FoldRound) (s : Shape) (n : ℕ) : Prop where
  anchors : cfg.anchors.val = s.anchors
  bits : cfg.bits.val = s.workBits
  probes : cfg.probes.val = s.fresh n
  dim : cfg.dim.val = n+s.m
  last : cfg.last = decide (n = 0)

private theorem sum {i j k : Usize} (h : i + j = ok k) : k.val = i.val + j.val := by
  have eq := UScalar.add_equiv i j
  rw [h] at eq
  exact eq.2.1

theorem round {r w} (aligned : Wire.Aligned origin r w) (f : Channel.Table)
    {c : Live} {cv : Security.Digest} (start : Framing.Stored (Channel.empty cv) c.channel)
    {s : Shape} {n : ℕ} {cfg : outer.protocol.FoldRound} (param : Parameters cfg s n)
    (small : s.workBits + 7 < 64) (positive : 0 < s.workBits)
    {d out : Deferred} {a next : Buffer}
    (x : State F128 s (n+1))
    {offset : F128} (t : d.target = x.ready.target + correction offset d) (input : All a.slice x.anchors)
    (room : d.folds.val.length < Usize.max)
    (fit : d.probes.val.length + s.fresh n ≤ Usize.max)
    {reader : codec.WireReader} {after : Live}
    (run : outer.protocol.Deferred.fold_round (Framing.keyOracle f) d r c cfg a =
      ok (.Ok (),out,reader,after,next)) :
    ∃ (y : State F128 s n) (b : Security.Digest) (u : WireIn) (z : F128),
      z ≠ 1 ∧ y.path = x.path.push z ∧ y.count = s.fresh n ∧
      y.ordinary.linear = Binary.fold z x.ready.linear ∧
      (Outer.Wire.linear x → Outer.Wire.linear y) ∧
      out.folds.val = d.folds.val ++ [z] ∧ out.links = d.links ∧
      Updated offset d out next n y ∧ Wire.Aligned origin reader u ∧
      Framing.Stored (Channel.empty b) after.channel ∧
      ∀ {D X : Type} {O : D → Type} (lane : Lane s O) (go : Lane.Then s n X)
          l, Sampling.Consistent f l →
        Drift.Table.play f (Raw.program (lane.oneGame x cv w go)) (Channel.log f l c.oracle) =
        Drift.Table.play f (Raw.program (go b u y)) (Channel.log f l after.oracle) := by
  obtain ⟨head,width,k,header,points,answers,coins,r₁,r₂,c₁,c₂,c₃,
    add,read,ask,mul,reply,amount,draw,update⟩ := calls f cfg run
  have size : head.val = 2+s.anchors := by rw [sum add,param.anchors]; rfl
  have len : width.val = 2*s.fresh n := by
    have h := UScalar.mul_equiv 2#usize cfg.probes
    change UScalar.mul 2#usize cfg.probes = ok width at mul
    rw [mul] at h
    rw [h.2.1,param.probes]; rfl
  rw [param.last] at amount update
  have count : k.val = Split.count s n := by
    cases n with
    | zero =>
      cases Result.ok_injective amount
      rfl
    | succ n =>
      have eq : 1#usize + cfg.probes = ok k := amount
      rw [sum eq,param.probes,Split.count,Nat.add_comm]
      rfl
  obtain ⟨h,p,e,z,b,u,data,coords,fields,values,move,stored,play⟩ :=
    Wire.foldTranscript aligned f start s n small positive size param.probes param.dim len
      param.bits count read ask reply draw
  obtain ⟨ne,path,links,updated⟩ :=
    step_eq x h p e z t input room fit data coords fields values update
  refine ⟨_,b,u,z.2.1,ne,rfl,rfl,rfl,(fun lin => Outer.Wire.stays_linear x lin h.packet p e z),path,links,updated,move,stored,?_⟩
  intro D X O lane go l ok
  rw [play lane x go l ok,ite_eq_right ne]

end Ironwood.Verifier.Rust.Fold
