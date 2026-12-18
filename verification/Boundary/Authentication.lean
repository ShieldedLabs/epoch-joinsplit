import Ironwood.Commitment.Opening

/-! Forward authentication. The verifier needs only the encoding direction
of the leaf layout. Hash each restored sample when its leaf is visited. -/
noncomputable section
namespace Ironwood.Boundary
open Drift Binary FiatShamir.Blake3 Inner Outer Commitment Projection LaneCodec

variable {b n : ℕ} (stage : BitVec 16) (width : 2^b = n*4)

def leaf (base : ℕ) (v : Cube b GF128) :=
  let lane i j := bits (v ((Drift.Coding.index b).symm (Fin.cast width.symm (finProdFinEquiv (i,j)))))
  -- Four 128-bit lanes fill one compression block.
  let block i := ((lane i 0,lane i 1),(lane i 2,lane i 3))
  -- Bind each leaf to both the stage and its position in the tree.
  Blocks.hash Leaf.flags iv (stage ++ BitVec.ofNat 48 base) n true block

variable {J : Type} (value : J → Cube b GF128)

def root : {h : ℕ} → Proof J h → ℕ → Algo Answer Digest
  -- A hidden subtree supplies a digest. An opened leaf is hashed from its values.
  | _, .hidden d, _ => .done d
  | _, .leaf j, i => leaf stage width i (value j)
  | h+1, .branch l r, i =>
    (root l i).bind fun a =>
    (root r (i + 2^h)).bind fun b => compress (iv,(a,b),0,64,4)

variable {s : Schedule}

def authenticate (id : BitVec 16) (w : 2^s.shape.depth = n*4) (o : Opening GF128 s)
    (digest : Digest) (path : Path GF128 s.shape.depth 0)
    (pos : Fin s.queries ↪ s.Position) (y : Fin s.queries → GF128) :=
  -- Use the folded symbol y[j] and the sent lanes to recover lane zero.
  let v j := restore path (y j) (o.sent j)
  (root id w v o.tree 0).bind fun d => .done
    -- Check the root, the recovery divisor and the index of every requested leaf.
    (d = digest ∧ coefficient path ≠ 0 ∧ ∀ j, o.tree.opening 0 (pos j).val = some j)

theorem root_eq {h : ℕ} (t : Proof J h) (i : ℕ) :
    root stage width value t i = (t.map value).hash (layout stage b n width) i := by
  induction t generalizing i with
  | hidden => rfl
  | leaf => rfl
  | branch _ _ l r => rw [root,Proof.map,Proof.hash,l,r]; rfl

theorem authenticate_eq (id : BitVec 16) (w : 2^s.shape.depth = n*4) (o : Opening GF128 s)
    (digest : Digest) (path : Path GF128 s.shape.depth 0)
    (pos : Fin s.queries ↪ s.Position) (y : Fin s.queries → GF128) :
    authenticate id w o digest path pos y =
      o.check (layout id _ n w) digest path pos y := by
  simp only [authenticate,root_eq,Opening.check]

end Ironwood.Boundary
