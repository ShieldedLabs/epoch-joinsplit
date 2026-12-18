import Review.Protocol.Folds
import Review.Protocol.Knowledge

/-! One honest typed attempt for a supplied linear claim. The bridge
supplies the claim and handles its mask multiplier. Neither a rank test
nor terminal reconstruction is part of the sender. -/
noncomputable section
namespace Review.Protocol.Honest
open Drift Binary Folding Ironwood Boundary Online Outer Inner Check
open OuterProof (Tree FirstTree Trials Statement Proof FirstResult commit)
open Sender (TableAt Stage Split Next)
open FiatShamir.Blake3 (Digest)
open scoped Classical BigOperators
set_option maxRecDepth 6500
set_option synthInstance.maxSize 5000
set_option maxHeartbeats 900000

/-- Fix the basis before hashing. Both halves remain in every stage key. -/
def scalar (d : Digest) : F := Commitment.LaneCodec.bits.symm d.1
def basis (a : Stamp) := scalar a.state

theorem uniform (pay : Digest → ℝ) :
    (𝔼 d, pay d) = 𝔼 z : F, 𝔼 t, pay (Commitment.LaneCodec.bits z,t) := by
  rw [← Finset.univ_product_univ,Finset.expect_product]
  exact (Fintype.expect_equiv Commitment.LaneCodec.bits _ _ (fun _ => rfl)).symm

variable {s : Schedule} {b : Shape} (code : RS.Code s F)

def encoded (u : TableAt s) (i : s.Position) : Cube s.shape.depth F :=
  fun j => code.encode (u j) i

def firstTree (w : Composition.Word) (d : Digest) :=
  commit (s := First.schedule) (n := 4) 0 rfl (encoded (setup (scalar d)).first w)

def initial (ids : List (Nonce First.shape)) (w : Composition.Word)
    (claim : Stamp → EntryPin → Boundary.Claim) (a : Stamp) :
    Check (Online.Reply (.first a)) FirstResult := do
  let p ← ask (O := Online.Reply (.first a)) .entry
  require (suffix 9 p)
  let pin : EntryPin := ⟨p,fun i => eval (p i) w⟩
  let x := Folding.start (s := First.shape) (claim a pin) p pin.values
  let r ← rounds Routes.Closed 9 ids First.shape.depth x w []
  pure (pin,r)

def next (bits : ℕ) (layout : Split s b) (u : TableAt s) (tree : Tree s.logN)
    (r : Stage s) (ids : List Link.Trial) (nonces : List (Nonce b)) :
    Check (transition s b) (Next s b) := do
  let t := layout r.column
  let points ← ask (O := transition s b) .entry
  require (suffix bits points)
  let y := fun j => eval (points j) t
  let pin : Link.Context F s.shape b := (r.exit,⟨points,y⟩)
  let (i,pos,_) ← Sender.positions (s := s) ids pin
  let old : Online.Disclosure s := ⟨OuterProof.reveal (encoded code u) tree pos,
    fun j => code.encode (r.column Fin.elim0) (pos j)⟩
  let (j,w) ← Sender.weights (s := s) ids (b := b) ⟨pin,i.1,0,pos⟩
  let claim := carry (s := s) (b := b) code.encode layout.symm r.exit pos old.values w
  let out ← rounds (Link.Result Routes.Closed) bits nonces b.depth
    (Folding.start claim points y) t (outgoing r.exit)
  pure ⟨y,i,j,old,out⟩

def terminal (u : TableAt Third.schedule) (tree : Tree Third.schedule.logN)
    (r : Stage Third.schedule) (ids : List Link.Trial) : Check Sender.EndOracle Sender.Last := do
  let tail := (Terminal.split r.column).2
  let (i,pos,_) ← Search.find (O := Sender.EndOracle) (fun i => .inl (r.exit,tail,i))
    (m := 2^queryBits) (fun _ => Equiv.refl (Link.Reservation Third.schedule.Position
      Third.schedule.queries)) ids
  pure ((tail,i),OuterProof.reveal (OuterProof.encoded Third.schedule u) tree pos)

variable (ids : Trials) (w : Composition.Word) (claim : Stamp → EntryPin → Boundary.Claim)

/-- Retain the last exit privately to state the condition for acceptance. -/
def later (tree : FirstTree) (a : Stamp) (r : FirstResult) :
    Check Online.Oracle (Proof × Terminal.Exit F) := do
  let codes := setup (basis a)
  let t := Link.splitColumn F 4 12 r.2.column
  let middle ← useAlgo (commit (n := 4) 1 rfl (encoded codes.second t))
  let b := { a with root := middle.digest }
  let y ← atKey (.second a b) (next codes.first 5 (b := Second.shape)
    (Link.splitColumn F 4 12) w tree r.2 ids.link ids.second)
  let u := Link.splitColumn F 5 7 y.result.column
  let last ← useAlgo (commit (n := 8) 2 rfl (OuterProof.encoded Third.schedule u))
  let c := { a with root := last.digest }
  let z ← atKey (.third a b c) (next codes.second 2 (b := Third.shape)
    (Link.splitColumn F 5 7) t middle y.result ids.link ids.third)
  let endMsg ← atKey (.terminal a b c) (terminal u last z.result ids.link)
  pure (⟨b,c,⟨r.1.values,r.2.message,y.message,z.message,endMsg.1,y.old,z.old,endMsg.2⟩⟩,z.result.exit)

abbrev Attempt := (Statement × Proof) × Terminal.Exit F

def send (tree : FirstTree) (a : Stamp) : Check Online.Oracle Attempt := do
  let r ← atKey (.first a) (initial ids.first w claim a)
  let p ← later ids w tree a r
  pure ((⟨a,claim a r.1⟩,p.1),p.2)

def attempt (x : Security.Public) (d : Digest) : Check Online.Oracle Attempt := do
  let tree ← useAlgo (firstTree w d)
  send ids w claim tree (Reference.stamp x ⟨d,tree.digest⟩)

def prove (x : Security.Public) (d : Digest) : Check Online.Oracle (Statement × Proof) := do
  let r ← attempt ids w claim x d
  pure r.1

end Review.Protocol.Honest
