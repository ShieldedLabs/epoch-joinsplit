import Review.Link

/-! Send the tail of the last column. Refuse if the head cannot be
recovered uniquely or if the opening would divide by zero. -/
noncomputable section
namespace Review.Sender
open DriftLab Binary Ironwood Boundary Check Online Outer Inner
open Review.OuterProof
open scoped Classical
set_option maxRecDepth 6000
set_option synthInstance.maxSize 5000
set_option maxHeartbeats 900000

abbrev Last := Terminal.Message GF128 × Commitment.Opening GF128 Third.schedule
abbrev EndOracle := Join (Terminal.Coins GF128) Routes.Closed

variable (u : TableAt Third.schedule) (tree : Tree Third.schedule.logN)
    (r : Stage Third.schedule) (ids : List Link.Trial)

def terminal : Check EndOracle Last := do
  require (Terminal.regular r.exit ∧ Commitment.Projection.coefficient r.exit.path ≠ 0)
  let tail := (Terminal.split r.column).2
  let (i,pos,_) ← Search.find (O := EndOracle) (fun i => .inl (r.exit,tail,i))
    (m := 2^queryBits) (fun _ => Equiv.refl (Link.Reservation Third.schedule.Position
      Third.schedule.queries)) ids
  pure ((tail,i),OuterProof.reveal (encoded Third.schedule u) tree pos)

theorem terminalCorrect (a b c : Stamp) (h : Online.Log) (root : c.root = tree.digest)
    (built : (commit (n := 8) 2 rfl (encoded Third.schedule u)).replay h = some tree)
    (valid : Faithful Third.schedule u r) (z : Last)
    (sent : Pass h (atKey (.terminal a b c) (terminal u tree r ids)) z) :
    Pass h (Boundary.close a b c r.exit z.1 z.2) r.column := by
  simp only [pass_key,terminal,pass_bind,pass_require,pass_pure] at sent
  obtain ⟨_,⟨reg,coeff⟩,⟨i,pos,tape⟩,sample,rfl⟩ := sent
  let tail := (Terminal.split r.column).2
  have hit : (Family.slice h (.terminal a b c)).lookup (.inl (r.exit,tail,i)) =
      some (0,pos,tape) :=
    Search.winner (O := EndOracle) (fun k => .inl (r.exit,tail,k))
      (m := 2^queryBits) (fun _ => Equiv.refl (Link.Reservation Third.schedule.Position
        Third.schedule.queries)) _ _ _ _ sample
  have column : solve r.exit tail = some r.column := by
    refine (solve_eq _ _).trans ((Terminal.reconstruct_iff _ _ _).mpr ?_)
    exact ⟨reg,rfl,valid.1.2.2⟩
  have auth := (columnAuthentic (s := Third.schedule) (n := 8) 2 rfl tree pos
    (by decide) (by decide) u h _ _ valid.2.2 built).mpr coeff
  rw [scope_replay] at auth
  unfold Boundary.close
  refine (pass_bind ..).mpr ⟨r.column,(pass_need ..).mpr column,?_⟩
  refine (pass_bind ..).mpr ⟨(0,pos,tape),(pass_key ..).mpr ((pass_ask ..).mpr hit),?_⟩
  refine (pass_bind ..).mpr ⟨(),(pass_require ..).mpr ⟨rfl,valid.1⟩,?_⟩
  refine (pass_bind ..).mpr ⟨True,(pass_key ..).mpr ((pass_use ..).mpr ?_),?_⟩
  · rw [root]
    exact auth
  · let inst : Decidable True := Classical.propDecidable True
    exact (pass_bind ..).mpr ⟨(),(pass_require ..).mpr trivial,rfl⟩

end Review.Sender
