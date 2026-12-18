import Boundary.Compression.OuterLevel

/-! A complete leaf batch and the exact sequence of parent hashes
produce an authenticated opening for the ideal stage log. -/
noncomputable section
namespace Ironwood.Boundary.Simulator.Flow.Tree
open Drift Security Speculation Binary Ironwood.Inner
open Commitment (Layout Opening)
open Drift.Projection (Sent coefficient restore)
open Drift.Frontier (Node)
open scoped Classical
set_option maxHeartbeats 850000
set_option maxRecDepth 5400

variable {s : Outer.Schedule} (fmt : Layout (Cube s.shape.depth GF128))
    (path : Binary.Path GF128 s.shape.depth 0)
    (pos : Fin s.queries ↪ s.Position) (y : Fin s.queries → GF128)
    (sent : Fin s.queries → Sent GF128 s.shape.depth)

def leaf (i : Fin s.queries) := blocks fmt.iv (fmt.counter (pos i).val) fmt.blocks true
  (fmt.pack (restore path (y i) (sent i)))

def digest (f : Channel.Table) (i : Fin s.queries) :=
  fold fmt.iv (fmt.counter (pos i).val) f fmt.blocks true (fmt.pack (restore path (y i) (sent i)))

def node (i : Fin s.queries) : Game (Node Digest) :=
  Front.chain (fun d => .done ((pos i).val,d)) (leaf fmt path pos y sent i)

def batch (ss : List Digest) :=
  if coefficient path = 0 then Game.done none
  else Front.chain (fun ds => levels fmt s.logN ds ss)
    (each (node fmt path pos y sent) (List.finRange s.queries))

theorem batch_cost (ss : List Digest) :
    (batch fmt path pos y sent ss).within (s.queries*fmt.blocks+s.logN*s.queries) := by
  rw [batch]
  split
  · trivial
  · have one (i : Fin s.queries) : (node fmt path pos y sent i).within fmt.blocks := by
      exact Front.chain_cost (m := fmt.blocks) (q := 0) (blocks_cost _ _ _ _ _) (fun _ => trivial)
    have cost := each_then_cost (q := s.logN*s.queries) one (List.finRange s.queries)
      (fun ds => levels fmt s.logN ds ss) (by
        intro ds len
        rw [List.length_finRange] at len
        exact len ▸ levels_cost fmt s.logN ds ss)
    rwa [List.length_finRange] at cost

variable {g : Context} {m l : RawLog} {ss : List Digest} {root : Digest}

theorem batch_run (ok : Sampling.Consistent g.table m)
    (run : Drift.Table.play g.table (Raw.program (batch fmt path pos y sent ss)) m = (l,some root))
    (cut : l <+: g.raw) :
    ss.length = Drift.Frontier.siblingCount s.logN
      ((List.finRange s.queries).map fun i => (pos i).val) ∧
    ∃ o : Opening GF128 s, o.sent = sent ∧
      (o.check fmt root path pos y).replay (Online.raw g.ideal) = some True := by
  rw [batch] at run
  split at run
  · cases (show (none : Option Digest) = some root from congrArg Prod.snd run)
  rename_i nz
  rw [Front.chain_play] at run
  let js := List.finRange s.queries
  obtain ⟨u,ds,e⟩ : ∃ u ds, Drift.Table.play g.table
      (Raw.program (each (node fmt path pos y sent) js)) m = (u,ds) := ⟨_,_,rfl⟩
  rw [e] at run
  dsimp only at run
  have pre := extends_log g.table (Raw.program (levels fmt s.logN ds ss)) u
  rw [run] at pre
  let d := digest fmt path pos y sent g.table
  have cert (i : Fin s.queries) : Certifies g (node fmt path pos y sent i) ((pos i).val,d i)
      ((fmt.hash (pos i).val (restore path (y i) (sent i))).replay (Online.raw g.ideal) =
        some (d i)) := by
    apply (blocks_replay (g := g) fmt.iv (fmt.counter (pos i).val) fmt.blocks true
      (fmt.pack (restore path (y i) (sent i)))).chain
    intro hit
    exact pure _ hit
  obtain ⟨eq,seen⟩ := each_replay cert js ok e (pre.trans cut)
  obtain ⟨found,logged⟩ := levels_run fmt (g.consistent.before (pre.trans cut)) run cut
  rw [eq] at found logged
  constructor
  · simpa [List.map_map,Function.comp_def] using Drift.Frontier.count_eq _ found
  · exact Verifier.Authentication.opening (Online.raw g.ideal) (hash fmt g.table) fmt root path pos y
      sent d js ss (fun i => by simp [js]) nz (fun i => seen i (by simp [js])) logged found

end Ironwood.Boundary.Simulator.Flow.Tree
