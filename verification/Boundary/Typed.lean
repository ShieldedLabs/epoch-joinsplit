import Boundary.BackwardPass
import Boundary.Ideal
import Boundary.Layout

/-!
# Recovery knowledge with typed Fiat–Shamir queries

Start with Guarantee, then follow failure, accepts and recovered.
Online.Oracle gives each structured trial its own uniform answer and
gives Merkle compression its own random function. Both share a log. Repeated
keys reuse their answers. Distinct attempts, including failed work and
abandoned branches, all draw from the same budget. Count the entire
run, including any verifier queries needed to complete the transcript.
The unit of cost is one typed trial or one Merkle compression call.

Acceptance is a relation on completed public transcripts. It includes the
inner replay under every pad interpretation, the response and mask checks,
the RS rounds and authenticated openings. It does not parse bytes or derive
challenges from a streaming hash. The byte theorem proves that extra step.
-/
noncomputable section
namespace Ironwood.Boundary.RSM2.Typed
open Ironwood.Composition Ironwood.Security RecoveryJoinSplit
open scoped Classical

/-- An arbitrary rule binds the 200 public bytes to a branch. Its input ends
strictly before the first inner or bridge trial for this stamp and pin.
The adversary may choose which branch to submit after all answers arrive. -/
abbrev StatementRule := Online.Log → Online.Stamp → Online.EntryPin → Public

variable {C : R1CS.ChipCircuit} (kernel : Certified C) (p : Placement.Checked)

def accepts (bind : StatementRule) (h : Online.Log) (x : Public) (t : Transcript) :=
  x = bind (Adaptive.prior h t.outer.a t.pin) t.outer.a t.pin ∧
  t.Accepts Online.Setup.standard (binary kernel.dimensions x) p.layout h

/-- Save what the verifier already computed. The last column comes from
the 27 anchors, five fresh equations and 96 transmitted coordinates.
A singular system provides no exit. No committed word is supplied. -/
def save (t : Transcript) : Option Online.Exits :=
  (Outer.Terminal.reconstruct t.outer.z t.outer.last.1).map t.outer.exits

/-- Only the statement, verifier exits and final Merkle query log cross
into extraction. Follow Inventory.recover to read the three partial
words through the reverse index and decode in stage order 3, 2, 1. -/
def inspect (x : Public) (z : Online.Exits) (l : Commitment.History) :=
  let index := Index.build (Raw.history l)
  let (value,work) := Inventory.recover kernel.dimensions kernel.certificate
    p.layout.privateAt x index z
  (value,index.edges,work)

def extract (x : Public) (t : Transcript) (l : Commitment.History) : Option Transfer :=
  (save t).bind fun z => (inspect kernel p x z l).1

def recovered (x : Public) (t : Transcript) (l : Commitment.History) :=
  ∃ s w, extract kernel p x t l = some w ∧
    Statement.decode x = some s ∧ s.encode = x ∧
    transferRules Orchard.parameters s w ∧ Sequential.defined Orchard.parameters s w

/-- One bad event covers every accepted transcript supported by the log.
The extractor receives neither the structured oracle nor the choice rule. -/
def failure (bind : StatementRule) (h : Online.Log) :=
  ∃ x t, accepts kernel p bind h x t ∧ ¬recovered kernel p x t (Online.raw h)

/-- The budget starts after save. It excludes verification, including
the single terminal system already solved there. The stage triples count
scalar decodes, evaluation positions and the exclusive degree bound.
A human still prices each operation, including support selection and decoding. -/
structure Guarantee : Prop where
  cost : ∀ x z l,
    let (_,edges,w) := inspect kernel p x z l
    edges ≤ 1152 * l.length ∧ w.reverseProbes ≤ 7733245 ∧
    w.stages = [⟨32,2^17,128⟩,⟨16,2^18,4096⟩,⟨16,2^20,65536⟩] ∧
    w.witnessReads = 342
  knowledge : ∀ (bind : StatementRule) (q : ℕ) {X : Type} (run : DriftLab.Algo Online.Oracle X),
    Calls run q → run.prob (fun h _ => failure kernel p bind h) ≤
      (q : ℝ) / 2^128 + 4 * q * (q + 1) / 2^256

/-! ## Proofs -/
set_option maxRecDepth 5000

theorem saved {bind h x t} (pass : accepts kernel p bind h x t) :
    t.outer.z.count = 5 ∧ ∃ z, save t = some z := by
  obtain ⟨col,_,eq,_⟩ := pass.2.outer.2.2.2
  exact ⟨((Outer.Terminal.reconstruct_iff ..).mp eq).1.1,_,by rw [save,eq,Option.map_some]⟩

theorem counted (x z l) :
    let (_,edges,w) := inspect kernel p x z l
    edges ≤ 1152 * l.length ∧ w.reverseProbes ≤ 7733245 ∧
    w.stages = Inventory.batches ∧ w.witnessReads = 342 := by
  have edge := Index.edges (Raw.history l)
  rw [Raw.history,List.length_map] at edge
  exact ⟨edge,Inventory.recover_cost ..⟩

private theorem sameTrees (z : Online.Exits) (l : Commitment.History)
    (safe : Commitment.Safe Commitment.LaneCodec.iv l) :
    z.trees (Raw.treeCalls (Raw.history l)) = z.trees l := by
  rw [Raw.treeCalls,Raw.entries_history]
  unfold Online.Exits.trees
  congr 1 <;> funext i <;> exact safe.tree_extract _ _ _ 0 i.val

private def choose (bind : StatementRule) : Choose :=
  fun h a pin => (bind h a pin,p.layout)

/-- A successful mathematical extraction gives the same transfer from
just the public transcript and final Merkle log. Safety and the absence
of late hits are checked only in the mathematical proof. -/
theorem agrees {h x t w}
    (pass : Composition.Transcript.Accepts Online.Setup.standard
      (binary kernel.dimensions x) p.layout h t)
    (found : Boundary.extract kernel.dimensions kernel.certificate
      Online.Setup.standard x p.layout h t = some w) :
    extract kernel p x t (Online.raw h) = some w := by
  unfold Boundary.extract at found
  split at found
  · rename_i good
    obtain ⟨packed,table,result⟩ := Option.bind_eq_some_iff.mp found
    obtain ⟨word,decoded,rfl⟩ := Option.map_eq_some_iff.mp table
    obtain ⟨col,_,exit,_⟩ := pass.outer.2.2.2
    have back := Online.backward_eq Online.Setup.standard good.1 good.2 exit decoded
    simp only [extract,save,exit,Option.map_some,Option.bind_some,inspect,
      Inventory.recover_eq,sameTrees _ _ good.1,back]
    exact result
  · contradiction

private theorem covers (bind : StatementRule) (h : Online.Log) (bad : failure kernel p bind h) :
    Boundary.Failure kernel.dimensions kernel.certificate Online.Setup.standard (choose p bind) h := by
  obtain ⟨x,t,⟨rfl,pass⟩,miss⟩ := bad
  refine ⟨t,pass,?_⟩
  rintro ⟨w,found,s,encoded,valid⟩
  exact miss ⟨s,w,agrees kernel p pass found,
    (congrArg Statement.decode encoded.symm).trans (Statement.decode_encode s),encoded,valid⟩

theorem end_to_end : Guarantee kernel p where
  cost := counted kernel p
  knowledge bind q _ run cap := by
    apply le_trans _ (ideal kernel.dimensions kernel.certificate
      (Online.Setup.valid Online.Setup.standard) (choose p bind) run cap)
    exact run.prob_le_of_replay fun h _ _ => covers kernel p bind h

end Ironwood.Boundary.RSM2.Typed
