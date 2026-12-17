import Rust.StageCalls
import Rust.Siblings

/-! The authenticated suffix common to both stage branches. The returned
channel includes all calls, even the tree queries made while the field
message was still pending. -/
noncomputable section
namespace Ironwood.Verifier.Rust.Stage
open Aeneas Aeneas.Std Result WP
open epoch_joinsplit epoch_joinsplit.field.gf128
open DriftLab Binary
open Ironwood.Security (Key Game)
open Ironwood.Boundary Simulator Simulator.Flow
open EntryCodec (Live)
open OuterMerkle
set_option maxHeartbeats 1400000
set_option maxRecDepth 6500

structure Parameters (code : outer.encoder.Encoder) (s : Outer.Schedule) (n : ℕ) : Prop where
  height : code.shape.log_n.val = s.logN
  queries : code.shape.queries.val = s.queries
  depth : code.shape.fresh.val.length = s.shape.depth
  work : code.shape.query_bits = 18#u32
  small : s.logN < 32
  fit : s.queries ≤ 2^s.logN
  width : 2^s.shape.depth = n * 4
  positive : 1 ≤ n
  lanes : 2^s.shape.depth ≤ 32
  room : s.queries * Opening.stride s < Usize.max

variable {code : outer.encoder.Encoder} {s : Outer.Schedule} {n : ℕ}
    (p : Parameters code s n)

def layout (p : Parameters code s n) :=
  Commitment.LaneCodec.layout code.id.bv s.shape.depth n p.width

include p in
private theorem width_eq : code.shape.width ⦃ z => z.val = 2^s.shape.depth ⦄ := by
  have depth : code.shape.fresh.len.val = s.shape.depth := p.depth
  have bound := p.lanes
  have small : s.shape.depth < 32 := by
    by_contra! h
    have := Nat.pow_le_pow_right (by decide : 0 < 2) h
    omega
  have bits : code.shape.fresh.len.val < UScalarTy.Usize.numBits := by
    rw [depth]
    change s.shape.depth < System.Platform.numBits
    rcases System.Platform.numBits_eq with hb | hb <;> omega
  have fit : 2^s.shape.depth < Usize.size := by
    rw [Usize.size_scalarTac_eq.2]
    apply Nat.pow_lt_pow_right (by decide)
    rcases System.Platform.numBits_eq with hb | hb <;> omega
  unfold outer.Stage.width
  step as ⟨w,shift⟩
  rw [shift,Nat.shiftLeft_eq,depth,one_mul,Nat.mod_eq_of_lt fit]

include p in
private theorem lane_count {width stride k : Usize} (hw : code.shape.width = ok width)
    (hs : width - 1#usize = ok stride) (hk : stride * code.shape.queries = ok k) :
    k.val = s.queries * Opening.stride s := by
  have size := Draw.post hw (width_eq p)
  have pos : (1#usize).val ≤ width.val := by
    rw [size]
    exact Nat.one_le_pow _ _ (by decide)
  have len : stride.val = Opening.stride s := by
    rw [(Draw.post hs (UScalar.sub_spec pos)).1,size]
    rfl
  have val : stride.val * code.shape.queries.val = s.queries * Opening.stride s := by
    rw [len,p.queries,Nat.mul_comm]
  have fits : stride.val * code.shape.queries.val ≤ Usize.max := val ▸ p.room.le
  exact (Draw.post hk (Usize.mul_spec fits)).trans val

theorem Opened.play (f : Channel.Table) (path : Path F128 s.shape.depth 0)
    (pos : Fin s.queries ↪ s.Position) (y : Fin s.queries → F128)
    {ids : Indices} {ys : Values} {folds : Slice F128}
    (order : ids.val = List.ofFn fun j => Positions.index p.small (pos j))
    (values : ys.val = List.ofFn y) (coins : folds.val = Verifier.Leaf.draws path)
    {root : Wire.Digest} {r w last} (aligned : Wire.Aligned r w)
    {c out : Live} {state : Channel.State} {prior : List Key}
    (tracked : Wire.Following prior state c)
    (opened : Opened f code root folds ids ys r last c out)
    {l : Speculation.RawLog} (ok : Sampling.Consistent f l) :
    ∃ u t, Wire.Aligned last u ∧ First.Tracks t out ∧
      ∀ {X : Type} (go : WireIn → Channel.State → Game (Option X)),
        (∀ v z cs, go v {z with calls := cs} = go v z) →
        Table.play f (Raw.program
          (Opening.authenticate (layout p) (toDigest root) path pos y state w (OuterMerkle.resume go)))
          (Channel.log f (Channel.log f l prior) state.calls) =
          Table.play f (Raw.program (go u t)) (Channel.log f l out.oracle) := by
  obtain ⟨width,stride,k,lanes,mid,after,ss,calls,hw,hs,hk,read,auth,observe⟩ := opened
  have size := lane_count p hw hs hk
  have room : k.val < Usize.max := size.trans_lt p.room
  have ids' : ids.deref.val = List.ofFn fun j => Positions.index p.small (pos j) := by
    simpa [alloc.vec.Vec.deref] using order
  have ys' : ys.deref.val = List.ofFn y := by simpa [alloc.vec.Vec.deref] using values
  obtain ⟨t,u,move,stored,_,play⟩ :=
    opening f code.id p.width p.positive p.lanes (by have := p.small; omega)
      code.shape.log_n p.height path pos _ ids.deref (fun _ => rfl) ids' y ys.deref folds
      ys' coins root aligned (Wire.following_iff.mp tracked) k size room read auth ok
  have tracked' : First.Tracks {t with calls := calls} {after with oracle := calls} :=
    ⟨⟨stored.bound,stored.cv,stored.len,stored.data⟩,rfl⟩
  have final := Draw.post observe (siblings_eq f tracked' ss)
  refine ⟨u,_,move,final,?_⟩
  intro X go same
  specialize play (OuterMerkle.resume go)
  unfold Wire.prepend at play
  rw [reset _ _ _ _ _ _ _ _ go same] at play
  simp only [Channel.log,List.foldl_append] at play
  rw [final.2]
  exact play.trans (resume_eq f go same t _ u calls ok)

end Ironwood.Verifier.Rust.Stage
