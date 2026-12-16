import Boundary.RawLoops

/-! The raw channel after the initial packet draw. The first nonce
belongs to that draw. All remaining inputs come from the parsed frame. -/
noncomputable section
namespace Ironwood.Boundary.Simulator.Flow.Tagged
open DriftLab Security FieldStream Ironwood.Inner Speculation Ironwood.Privacy
open Verifier.Recovery (Frame)
open scoped Classical
set_option maxHeartbeats 650000
set_option maxRecDepth 6000
set_option synthInstance.maxSize 6000

def messages {A : Type} : (n : ℕ) → (Fin n → A) → Messages A n
  | 0,_ => ()
  | n+1,w => (w 0,messages n (Fin.tail w))

abbrev Cipher := Fin 114 → Verifier.Recovery.Word
abbrev Work := Fin 31 → UInt16

def decode (fields : Cipher) : Composition.Pads :=
  ⟨fun i => Verifier.Recovery.value (fields ⟨i.val,by omega⟩),
   messages 21 (fun j => (Verifier.Recovery.value (fields ⟨63+2*j.val,by omega⟩),
     Verifier.Recovery.value (fields ⟨64+2*j.val,by omega⟩))),
   Verifier.Recovery.value (fields 105),Verifier.Recovery.value (fields 106),
   messages 7 (fun j => Verifier.Recovery.value (fields ⟨107+j.val,by omega⟩))⟩

def steps (ns : Work) : Nonces := fun n => ns ⟨22-n,by omega⟩
def switches (ns : Work) : Nonces := fun n => ns ⟨30-n,by omega⟩

def pads (a : Frame) := decode a.ciphertext
def roundNonce (a : Frame) := steps a.nonces
def frobNonce (a : Frame) := switches a.nonces

theorem round_at (a : Frame) (i : Fin 21) :
    roundNonce a (20-i.val) = a.nonces ⟨2+i.val,by omega⟩ :=
  congrArg a.nonces (Fin.ext (by simp; omega))

theorem frob_at (a : Frame) (i : Fin 7) :
    frobNonce a (6-i.val) = a.nonces ⟨24+i.val,by omega⟩ :=
  congrArg a.nonces (Fin.ext (by simp; omega))

abbrev Resume := Digest → InnerTape → Game Bool

def body (a : Frame) (cv : Digest) (high : Entry.High) (next : Resume) : Game Bool :=
  let c := pads a
  game .skip cv (Entry.fields (List.ofFn c.skip)) (a.nonces 1) fun d z =>
    if h : offGrid (z (0 : Fin 1)) then
      sc (roundNonce a) 21 d c.rounds (initialPoint high) fun e ys =>
        game .mix e (Entry.fields [c.a,c.b]) (a.nonces 23) fun j mix =>
          fb (frobNonce a) 7 j c.frob fun out rho =>
            next out ⟨high,⟨z (0 : Fin 1),h⟩,step ys,mix,rho,label (Bridge.respond out)⟩
    else .done false

attribute [local irreducible] game sc fb

variable (a : Frame) (cv : Digest) (high : Entry.High) (next : Resume)

theorem body_cost {q : ℕ} (bound : ∀ d z, (next d z).within q) :
    (body a cv high next).within (46+q) := by
  rw [show 46+q = 15+(0+1+(21+(0+(1+1+(7+q))))) by omega]
  unfold body
  refine within _ _ _ _ _ (a := 15) (q := 21+(0+(1+1+(7+q)))) (by simp [fields_len]) ?_
  intro d z
  split
  · refine sc_cost _ _ _ _ (q := 0+(1+1+(7+q))) ?_
    intro e ys
    refine within _ _ _ _ _ (a := 0) (q := 7+q) (by simp [fields_len]) ?_
    intro j mix
    exact fb_cost _ _ _ (fun _ _ => bound _ _)
  · trivial

variable {a high next} {g : Context} {m : RawLog} {b : Block}

theorem initial_log {l : RawLog} {f : Channel.Table} {p : Game Bool}
    (run : Table.play f (Raw.program p) m = (l,true)) : m <+: l := by
  have pre := extends_log f (Raw.program p) m
  rw [run] at pre
  exact pre

abbrev Skipped := {z : GF128 // offGrid z}

def beginSkip (cv : Digest) (msg : Skip) (i : UInt16)
    (k : Digest → Skipped → Game Bool) :=
  game .skip cv (Entry.fields (List.ofFn msg)) i fun d z =>
    if h : offGrid (z (0 : Fin 1)) then k d ⟨z (0 : Fin 1),h⟩ else .done false

theorem unpack_skip {k : Digest → Skipped → Game Bool}
    (paid : Passed g m .skip b (fun d z =>
      if h : offGrid (z (0 : Fin 1)) then k d ⟨z (0 : Fin 1),h⟩ else .done false)) :
    ∃ z : Skipped, Accepted g b .skip (fun _ => z.val) ∧
      Table.play g.table (Raw.program (k (Bridge.resume g.table b) z))
        (recorded g.table m b Stage.skip.more) = (g.raw,true) := by
  obtain ⟨paid,go⟩ := paid
  dsimp only at go
  split at go
  · rename_i valid
    let z := (Stage.skip.coins g.table b).2 (0 : Fin 1)
    refine ⟨⟨z,valid⟩,?_,go⟩
    have single : (fun _ : Fin 1 => z) = (Stage.skip.coins g.table b).2 :=
      funext fun j => by fin_cases j; rfl
    erw [single]
    exact paid
  · cases (show false = true from congrArg Prod.snd go)

theorem accepted_at {s : Stage} {cv : Digest} {xs : Channel.Bytes} {i : UInt16}
    {k : Next s} {t : Channel.State}
    (ok : Sampling.Consistent g.table m)
    (run : Table.play g.table (Raw.program (game s cv xs i k)) m = (g.raw,true))
    (eq : Channel.absorb g.table (Channel.empty cv) xs = t) :
    Passed g (Channel.log g.table m t.calls) s (block s t i) k := by
  subst t
  exact accepted ok run

private theorem skip_aux {cv : Digest} {msg : Skip} {i : UInt16} {k : Digest → Skipped → Game Bool}
    (d : Digest) (calls : List Key)
    (eq : Channel.absorb g.table (Channel.empty cv) (Entry.fields (List.ofFn msg)) =
      ⟨d,trailer msg,calls⟩)
    (path : Channel.log g.table m calls <+: g.raw → through g 15 cv (chunks msg) d)
    (ok : Sampling.Consistent g.table m)
    (run : Table.play g.table (Raw.program (beginSkip cv msg i k)) m = (g.raw,true)) :
    ∃ (skip : Block) (z : Skipped) (p : RawLog),
      through g 15 cv (chunks msg) skip.1 ∧
      (∀ j : Fin 3, Commitment.LaneCodec.quad.symm skip.2 j.castSucc =
        Commitment.LaneCodec.bits (msg ⟨60+j.val,by omega⟩)) ∧
      Accepted g skip .skip (fun _ => z.val) ∧ Sampling.Consistent g.table p ∧
      Table.play g.table (Raw.program (k (Bridge.resume g.table skip) z)) p = (g.raw,true) := by
  let state : Channel.State := ⟨d,trailer msg,calls⟩
  let skip := block .skip state i
  let p₀ := Channel.log g.table m calls
  have c₀ : Sampling.Consistent g.table p₀ := Channel.consistent _ ok _
  have c₁ := Channel.consistent g.table c₀ (counters skip Stage.skip.more)
  unfold beginSkip at run
  obtain ⟨z,paid,go⟩ := unpack_skip (accepted_at (g := g) ok run eq)
  have h := initial_log go
  exact ⟨skip,z,_,path ((Channel.log_prefix _ _ _).trans h),pending msg _,paid,c₁,go⟩

theorem skip_run {cv : Digest} {msg : Skip} {i : UInt16} {k : Digest → Skipped → Game Bool}
    (ok : Sampling.Consistent g.table m)
    (run : Table.play g.table (Raw.program (beginSkip cv msg i k)) m = (g.raw,true)) :
    ∃ (skip : Block) (z : Skipped) (p : RawLog),
      through g 15 cv (chunks msg) skip.1 ∧
      (∀ j : Fin 3, Commitment.LaneCodec.quad.symm skip.2 j.castSucc =
        Commitment.LaneCodec.bits (msg ⟨60+j.val,by omega⟩)) ∧
      Accepted g skip .skip (fun _ => z.val) ∧ Sampling.Consistent g.table p ∧
      Table.play g.table (Raw.program (k (Bridge.resume g.table skip) z)) p = (g.raw,true) := by
  exact skip_aux _ _ (skip_absorb g.table cv msg) (fun h => recorded_path ok h) ok run

theorem body_run (ok : Sampling.Consistent g.table m)
    (run : Table.play g.table (Raw.program (body a (Bridge.resume g.table b) high next)) m =
      (g.raw,true)) :
    ∃ (bs : Sequence.Blocks) (t : InnerTape) (p : RawLog),
      bs.initial = b ∧ t.high = high ∧ t.origin = label (Bridge.respond (finalCV g.table bs)) ∧
      Reads g t bs (pads a) ∧ Sampling.Consistent g.table p ∧
      Table.play g.table (Raw.program (next (finalCV g.table bs) t)) p = (g.raw,true) := by
  let c := pads a
  unfold body at run
  obtain ⟨skip,z,p₀,path,pend,paid,c₁,go⟩ := skip_run (g := g) (msg := c.skip)
    (i := a.nonces 1) (k := fun d z =>
      sc (roundNonce a) 21 d c.rounds (initialPoint high) fun e ys =>
      game .mix e (Entry.fields [c.a,c.b]) (a.nonces 23) fun j mix =>
      fb (frobNonce a) 7 j c.frob fun out rho =>
        next out ⟨high,z,step ys,mix,rho,label (Bridge.respond out)⟩) ok run
  obtain ⟨bs,ys,_,⟨p₁,ok₁,mixing⟩,steps⟩ := sc_run (g := g) c₁ go (fun _ => b)
  let mid := tail g.table bs 21 (Bridge.resume g.table skip)
  let j := block .mix ⟨mid,Entry.fields [c.a,c.b],[]⟩ (a.nonces 23)
  obtain ⟨mix,sw⟩ := short (g := g) (by simp [fields_len]) ok₁ mixing
  dsimp only at sw
  obtain ⟨fs,rho,_,⟨p₂,ok₂,done⟩,switch⟩ :=
    fb_run (g := g) (Channel.consistent _ ok₁ _) sw (fun _ => b)
  let blocks : Sequence.Blocks := ⟨b,skip,bs,j,fs⟩
  let t : InnerTape := ⟨high,z,step ys,((Stage.mix).coins g.table j).2,rho,
    label (Bridge.respond (finalCV g.table blocks))⟩
  refine ⟨blocks,t,p₂,rfl,rfl,rfl,⟨⟨rfl,pair_tagged ..,mix,switch t (fun _ _ => rfl)⟩,
    path,pend,paid,steps t (fun _ _ => rfl)⟩,ok₂,done⟩

end Ironwood.Boundary.Simulator.Flow.Tagged
