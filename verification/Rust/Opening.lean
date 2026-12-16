module
public import Rust.Batch
public import Rust.Fields
public import Ironwood.Verifier.Authentication

@[expose] public section
noncomputable section
namespace Ironwood.Verifier.Rust
open Aeneas Aeneas.Std Result WP
open DriftLab Binary Folding FiatShamir.Blake3 Ironwood.Commitment Ironwood.Outer Projection
open epoch_joinsplit.field.gf128 epoch_joinsplit.codec Ironwood.Verifier.Leaf
open scoped Classical
set_option maxHeartbeats 1500000

variable {s : Schedule} (expected : Digest) (path : Path F128 s.shape.depth 0)
  (positions : Fin s.queries ↪ s.Position) (y : Fin s.queries → F128)
  (sent : Slice F128) (dig : Fin s.queries → Digest)
  (hash : Digest → Digest → Digest) (window : Slice Digest) (reader : WireReader)

def inputs (positions : Fin s.queries ↪ s.Position) (dig : Fin s.queries → Digest) :=
  List.ofFn fun j => ((positions j).val,dig j)

def transmitted (j : Fin s.queries) (lanes : List F128) :=
  decode s.shape.depth (chunk s.shape.depth lanes j.val)

/-- Only the calls for the accepted prefix must be in the history.
Binding is needed only for the last implication, to recover the frozen word. -/
def Authenticated (lanes : List F128) (siblings : List Digest) : Prop :=
  ∀ (layout : Layout (Cube s.shape.depth F128)) (l : History),
    (∀ j, (layout.hash (positions j).val
      (restore path (y j) (transmitted (s := s) j lanes))).replay l = some (dig j)) →
    Frontier.Logged layout l hash s.logN (inputs positions dig) siblings →
    ∃ o : Opening F128 s, o.sent = (fun j => transmitted (s := s) j lanes) ∧
      (o.check layout expected path positions y).replay l = some True ∧
      (Binding layout.iv l → Seen l expected → ∀ j,
        ((snapshot l expected).word layout s.logN (positions j)).map
          (fun x => path.apply x Fin.elim0) = some (y j))

/-- The native digest view groups 32 bytes, low word first. Its agreement
with the Rust slice cast and the digest representation is a caller premise. -/
def digestBytes (d : Digest) : List (BitVec 8) :=
  let little := fun x : BitVec 128 => List.ofFn fun j : Fin 16 => x.extractLsb' (8*j.val) 8
  little d.1 ++ little d.2

def remaining (r : WireReader) := (r.bytes.val.drop r.pos.val).map (·.bv)

structure Window : Prop where
  slots : window.val.length = (reader.bytes.val.length - reader.pos.val) / 32
  bytes : ∃ tail, remaining reader = window.val.flatMap digestBytes ++ tail

private theorem split_bytes (view : Window window reader) (ds : Slice Digest)
    (part : ds.val = window.val.take ds.val.length) (after : WireReader)
    (data : after.bytes = reader.bytes) (cursor : after.pos.val = reader.pos.val + ds.val.length * 32) :
    remaining reader = ds.val.flatMap digestBytes ++ remaining after := by
  obtain ⟨tail,wire⟩ := view.bytes
  have split : window.val = ds.val ++ window.val.drop ds.val.length := by
    conv => rhs; lhs; rw [part]
    exact (List.take_append_drop ..).symm
  have len (xs : List Digest) : (xs.flatMap digestBytes).length = xs.length * 32 := by
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      have size : (digestBytes x).length = 32 := by
        simp only [digestBytes,List.length_append,List.length_ofFn]
      rw [List.flatMap_cons,List.length_append,ih,size,List.length_cons,Nat.succ_mul,Nat.add_comm]
  have rest : remaining after = (remaining reader).drop (ds.val.length*32) := by
    simp only [remaining,data,cursor,← List.map_drop,List.drop_drop]
  rw [split,List.flatMap_append,List.append_assoc] at wire
  rw [rest,wire,← len,List.drop_left]

/-- Rejection leaves the reader alone. Success returns precisely the
observations for this opening, with the cursor at the next byte. -/
def Outcome (result : Option (Slice Digest)) (after : WireReader) : Prop :=
  match result with
  | none => after = reader ∧ (coefficient path = 0 ∨
      ∀ tail, Frontier.parse hash s.logN (inputs positions dig) window.val ≠ some (expected,tail))
  | some ds =>
      ds.val.length = Frontier.siblingCount s.logN (List.ofFn fun j => (positions j).val) ∧
      ds.val = window.val.take ds.val.length ∧
      after.bytes = reader.bytes ∧ after.pos.val = reader.pos.val + ds.val.length * 32 ∧
      after.pos.val ≤ reader.bytes.val.length ∧
      remaining reader = ds.val.flatMap digestBytes ++ remaining after ∧ coefficient path ≠ 0 ∧
      Frontier.root hash s.logN (inputs positions dig) ds.val = some expected ∧
      Authenticated expected path positions y dig hash sent.val ds.val

theorem authenticates {L P E : Type}
    (rs : Slice F128) (ids : Slice Usize) (values scratch : Slice F128)
    (buf : Authentication.Buffer Digest) (levels : Usize) (pos : Fin s.queries → Usize)
    (coins : rs.val = draws path) (sample : ids.val = List.ofFn pos)
    (indices : ∀ j, (pos j).val = (positions j).val) (ys : values.val = List.ofFn y)
    (wire : sent.val.length = s.queries * (2^s.shape.depth - 1))
    (space : scratch.val.length = 2^s.shape.depth) (fits : 2^s.shape.depth ≤ 32)
    (capacity : buf.val.length = s.queries) (height : levels.val = s.logN)
    (valid : reader.pos.val ≤ reader.bytes.val.length)
    (view : Window window reader)
    (copyD : core.marker.Copy Digest) (copyP : core.marker.Copy P)
    (leafInst : core.ops.function.Fn L (Usize × Slice F128) Digest) (leaf : L)
    (calls : LeafCalls path pos y dig leafInst leaf sent)
    (parentInst : core.ops.function.Fn P (Digest × Digest) Digest) (parent : P)
    (law : ∀ a b, parentInst.call parent (a,b) = ok (hash a b))
    (eqInst : core.ops.function.Fn E Digest Bool) (test : E)
    (compareRoot : ∀ d, eqInst.call test d = ok (decide (d = expected))) :
    epoch_joinsplit.outer.opening.authenticate copyD leafInst parentInst copyP eqInst
      rs ids values sent scratch buf levels window reader leaf parent test
      ⦃ out => Outcome expected path positions y sent dig hash window reader out.1 out.2.2.2 ⦄ := by
  unfold epoch_joinsplit.outer.opening.authenticate
  step with batch_eq path pos y dig leafInst leaf rs ids values sent scratch buf
    coins sample ys wire space fits capacity calls copyD
  split
  · rename_i okBatch
    have nz := b_post.mp okBatch
    have packed : Authentication.view nodes1 nodes1.val.length = inputs positions dig := by
      simp only [b_post1 okBatch,inputs,indices]
    step with Authentication.prefix_eq copyD parentInst copyP parent hash law nodes1 levels window
    rw [height,packed] at o_post
    rcases o with _ | ⟨d,u⟩
    · dsimp only at o_post
      simp [Outcome,o_post]
    · obtain ⟨bound,parsed⟩ := o_post
      simp only [compareRoot]
      by_cases same : d = expected
      · subst d
        simp
        step with advance_eq reader u valid (bound.trans_eq view.slots)
        rw [ite_eq_left b2_post]
        step as ⟨ds,part,len⟩
        have take : ds.val = window.val.take u.val := by simp [part,List.slice]
        have standalone : Frontier.root hash s.logN (inputs positions dig) ds.val = some expected := by
          rw [take,Frontier.take_iff]
          exact parsed
        simp only [Outcome]
        change ds.val.length = u.val at len
        have count := Frontier.count_eq hash standalone
        simp only [inputs,List.map_ofFn,Function.comp_def] at count
        refine ⟨count,?_⟩
        rw [len]
        refine ⟨take,b2_post1,b2_post2,b2_post3,?_,nz,standalone,?_⟩
        · exact split_bytes window reader view ds (by rw [len]; exact take) reader1 b2_post1
            (by rw [len]; exact b2_post2)
        intro layout l leaves logged
        rw [inputs,List.ofFn_eq_map] at standalone logged
        obtain ⟨o,fields,accepted⟩ := Frontier.opening l hash layout expected path positions y
          (fun j => transmitted (s := s) j sent.val) dig (List.finRange s.queries) ds.val
          List.mem_finRange nz leaves logged standalone
        refine ⟨o,fields,accepted,?_⟩
        intro bind seen
        exact reads_of_openings s layout _ (bind layout rfl seen) o accepted
      · simp [same,Outcome,parsed]
  · rename_i fail
    have z : coefficient path = 0 := by by_contra h; exact fail (b_post.mpr h)
    simp [Outcome,z]

/-- Compose the production field read with the successful opening. The
transmitted lanes in the Drift witness are now determined by the original
bytes. The scalar message at a link has a separate read of the same form. -/
theorem Outcome.fromWire (before : WireReader) (dst : Slice F128)
    (valid : before.pos.val ≤ before.bytes.val.length)
    (read : read_fields before dst = ok (true,reader,sent))
    (ds : Slice Digest) (after : WireReader)
    (accepted : Outcome expected path positions y sent dig hash window reader (some ds) after) :
    after.bytes = before.bytes ∧
    after.pos.val = before.pos.val + 16 * dst.val.length +
      32 * Frontier.siblingCount s.logN (List.ofFn fun j => (positions j).val) ∧
    after.pos.val ≤ before.bytes.val.length ∧
    Authenticated expected path positions y dig hash (Fields.decode before dst.val.length) ds.val := by
  have h := Fields.read_eq before dst valid
  rw [read,WP.spec_ok] at h
  split at h
  · obtain ⟨_,data,cursor,decoded⟩ := h
    obtain ⟨count,_,bytes,advance,bound,_,_,_,auth⟩ := accepted
    rw [decoded] at auth
    exact ⟨bytes.trans data,by rw [advance,cursor,count,Nat.mul_comm _ 32],data ▸ bound,auth⟩
  · simp at h

/-- At a link, the claimed scalars precede the transmitted lanes. No
prover-supplied scalar message is consumed at the terminal opening. -/
theorem Outcome.fromLink (start before : WireReader) (scalarBuf scalars dst : Slice F128)
    (valid : start.pos.val ≤ start.bytes.val.length)
    (first : read_fields start scalarBuf = ok (true,before,scalars))
    (ys : scalars.val = List.ofFn y)
    (read : read_fields before dst = ok (true,reader,sent))
    (ds : Slice Digest) (after : WireReader)
    (accepted : Outcome expected path positions y sent dig hash window reader (some ds) after) :
    after.bytes = start.bytes ∧
    after.pos.val = start.pos.val + 16 * (s.queries + dst.val.length) +
      32 * Frontier.siblingCount s.logN (List.ofFn fun j => (positions j).val) ∧
    List.ofFn y = Fields.decode start s.queries ∧
    Authenticated expected path positions y dig hash (Fields.decode before dst.val.length) ds.val := by
  have h := Fields.read_eq start scalarBuf valid
  rw [first,WP.spec_ok] at h
  split at h
  · rename_i enough
    obtain ⟨_,data,cursor,decoded⟩ := h
    have size := congrArg List.length (ys.symm.trans decoded)
    simp [Fields.decode] at size
    have ok : before.pos.val ≤ before.bytes.val.length := by rw [data,cursor]; exact enough
    obtain ⟨bytes,advance,_,auth⟩ := accepted.fromWire expected path positions y sent dig hash
      window reader before dst ok read ds after
    exact ⟨bytes.trans data,by rw [advance,cursor]; omega,
      by rw [← size] at decoded; exact ys.symm.trans decoded,auth⟩
  · simp at h

end Ironwood.Verifier.Rust
