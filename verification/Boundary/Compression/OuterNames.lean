import Boundary.Compression.BridgeOffers

/-! Outer request identities. A probe name identifies a raw family.
All closes under that name are reconstructed from the same probe CV,
canonical endpoint bytes and bounded nonce. Links and terminal trials
are priced individually and carry their own family name. -/
noncomputable section
namespace Ironwood.Boundary.Simulator
open DriftLab Folding Security FieldStream Ironwood.Inner
open scoped Classical
set_option maxHeartbeats 540000
set_option maxRecDepth 5000

def endpoints {s : Shape} {n : ℕ} (e : Reply GF128 s n) :=
  Entry.fields ((List.ofFn e).flatMap fun pair => [pair.1,pair.2])

def closing {s : Shape} {n : ℕ} (e : Reply GF128 s n) (i : Nonce s)
    (f : Channel.Table) (b : Block) : Block :=
  let t := Channel.absorb f (Channel.empty (Bridge.resume f b)) (endpoints e)
  Channel.block (Channel.prepare f t s.workBits) s.workBits (BitVec.ofNat 64 i.val)

def anchor (s : Online.Stamp) : Block := (s.state,(s.root,(0,0)))

inductive Origin where
  | free
  | fixed (id : Attempts.Label) (build : Channel.Table → Block → Block)

def direct (id : Attempts.Label) := Origin.fixed id (fun _ b => b)

def Origin.matches (f : Channel.Table) (b : Block) : Origin → Prop
  | .free => True
  | .fixed id build => ∃ p, label p = id ∧ build f p = b

theorem Origin.unique {f : Channel.Table} {a b : Block} {o : Origin}
    (bound : o ≠ .free) (left : o.matches f a) (right : o.matches f b) : a = b := by
  cases o with
  | free => contradiction
  | fixed id build =>
    obtain ⟨p,h,rfl⟩ := left
    obtain ⟨q,k,rfl⟩ := right
    rw [label_injective (h.trans k.symm)]

theorem direct_matches (id : Attempts.Label) (f : Channel.Table) (b : Block) :
    (direct id).matches f b ↔ label b = id := by simp [direct,Origin.matches]

def foldName {s : Shape} {D : Type} (entry : Origin) (other : D → Origin) :
    Ironwood.Outer.Key GF128 s D → Origin
  | .entry => entry
  | .probes _ _ id => direct id
  | .close _ _ id _ e i => .fixed id (closing e i)
  | .outside d => other d

def linkName {s t : Shape} {I : Type} {k : ℕ} :
    Ironwood.Outer.Link.Query GF128 I Empty s t k → Origin
  | .positions _ i | .weights _ i => direct i.2
  | .other d => nomatch d

def nameOf : Simulator.Request → Origin
  | ⟨.first _,q⟩ => foldName .free Empty.elim q
  | ⟨.second _ s,q⟩ => foldName (direct (label (anchor s))) linkName q
  | ⟨.third _ _ s,q⟩ => foldName (direct (label (anchor s))) linkName q
  | ⟨.terminal _ _ _,.inl r⟩ => direct r.2.2.2
  | ⟨.terminal _ _ _,.inr d⟩ => nomatch d
  | ⟨.raw,_⟩ | ⟨.inner ..,_⟩ | ⟨.bridge ..,_⟩ => .free

end Ironwood.Boundary.Simulator
