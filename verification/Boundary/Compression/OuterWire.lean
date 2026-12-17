import Boundary.Compression.OuterPath

/-! Recover the actual fold messages on the two sides of a probe.
The nonce comes from the high limb of the pending tagged block. -/
noncomputable section
namespace Ironwood.Boundary.Simulator.Flow
open DriftLab Folding Security FieldStream Ironwood.Inner Ironwood.Outer
open scoped Classical
set_option maxRecDepth 5500
set_option maxHeartbeats 690000

structure Format (A : Type) (bits : ℕ) where
  blocks : ℕ
  tail : ℕ
  fit : Frame.Fits tail bits
  toFields : A → Fin (blocks*4+tail) → GF128
  fromFields : (Fin (blocks*4+tail) → GF128) → A
  recover : Function.LeftInverse fromFields toFields

namespace Format
variable {A : Type} {bits : ℕ} (a : Format A bits)

def bytes (x : A) := Entry.fields (List.ofFn (a.toFields x))
def block (f : Channel.Table) (cv : Digest) (x : A) (i : BitVec 64) :=
  Frame.family f cv (a.toFields x) bits i
def parse (ws : Fin a.blocks → Chunk) (b : Block) :=
  a.fromFields (Frame.parse (t := a.tail) ws b)

theorem read (f : Channel.Table) (cv : Digest) (x : A) (i : BitVec 64) :
    a.parse (Frame.full (a.toFields x)) (a.block f cv x i) = x := by
  rw [parse,block,Frame.roundtrip _ _ _ a.fit,a.recover]

def plain {k : ℕ} (pos : 0 < k) (encode : A → Fin k → GF128) (decode : (Fin k → GF128) → A)
    (inv : Function.LeftInverse decode encode) : Format A 0 :=
  let n := (k-1)/4
  let t := k-n*4
  have len : n*4+t = k := by unfold t n; omega
  ⟨n,t,by simp only [Frame.Fits,lt_self_iff_false,ite_false]; unfold t n; omega,
   fun x i => encode x (i.cast len), fun u => decode (fun i => u (i.cast len.symm)),
   fun x => by simp only [Fin.cast_cast,Fin.cast_refl,id_eq]; exact inv x⟩

variable (s : Shape)

def header : Format (Wire.Header GF128 s) 0 :=
  plain (k := s.anchors+2) (by omega)
    (fun h => Fin.cons h.constant (Fin.cons h.quadratic h.slopes))
    (fun u => ⟨u 0,Fin.tail u 0,Fin.tail (Fin.tail u)⟩)
    (fun h => by simp)

theorem header_bytes (h : Wire.Header GF128 s) :
    (header s).bytes h = Entry.fields (h.constant :: h.quadratic :: List.ofFn h.slopes) := by
  unfold bytes
  have len : (header s).blocks*4+(header s).tail = s.anchors+2 := by
    simp only [header,plain]; omega
  rw [List.ofFn_congr len]
  have uncast : (fun i => (header s).toFields h (i.cast len.symm)) =
      Fin.cons h.constant (Fin.cons h.quadratic h.slopes) := rfl
  rw [uncast]
  simp [List.ofFn_succ]

def pairs (n : ℕ) (pos : 0 < s.workBits) : Format (Reply GF128 s n) s.workBits :=
  let k := s.fresh n * 2
  let m := k/4
  let t := k%4
  have len : m*4+t = k := by unfold m t; omega
  let encode := fun (e : Reply GF128 s n) (j : Fin (m*4+t)) =>
    let p := finProdFinEquiv.symm (Fin.cast len j : Fin (s.fresh n * 2))
    if p.2 = (0 : Fin 2) then (e p.1).1 else (e p.1).2
  let decode := fun (u : Fin (m*4+t) → GF128) (i : Fin (s.fresh n)) =>
    (u (Fin.cast len.symm (finProdFinEquiv (i,(0 : Fin 2)))),
     u (Fin.cast len.symm (finProdFinEquiv (i,(1 : Fin 2)))))
  ⟨m,t,by rw [Frame.Fits,ite_eq_left pos]; unfold t; omega,encode,decode,by
    intro e
    funext i
    simp only [encode,decode,Fin.cast_cast,Fin.cast_refl,id_eq,Equiv.symm_apply_apply]
    simp⟩

theorem pair_bytes {n : ℕ} (pos : 0 < s.workBits) (e : Reply GF128 s n) :
    (pairs s n pos).bytes e = endpoints e := by
  have len : (pairs s n pos).blocks*4+(pairs s n pos).tail = s.fresh n * 2 := by
    simp only [pairs]; omega
  rw [bytes,List.ofFn_congr len,List.ofFn_mul,endpoints,List.flatMap_def,List.map_ofFn]
  apply congrArg Entry.fields
  apply congrArg List.flatten
  apply congrArg List.ofFn
  funext j
  have get (i : Fin 2) :
      (pairs s n pos).toFields e (Fin.cast len.symm (finProdFinEquiv (j,i))) =
        if i = 0 then (e j).1 else (e j).2 := by
    change (let p := finProdFinEquiv.symm (finProdFinEquiv (j,i))
            if p.2 = 0 then (e p.1).1 else (e p.1).2) = _
    rw [Equiv.symm_apply_apply]
  trans List.ofFn (fun i : Fin 2 => if i = 0 then (e j).1 else (e j).2)
  · apply congrArg List.ofFn
    funext i
    refine Eq.trans ?_ (get i)
    apply congrArg ((pairs s n pos).toFields e)
    apply Fin.ext
    change j.val * 2 + i.val = i.val + 2 * j.val
    omega
  · simp [List.ofFn_succ]

def attempt (b : Block) : Nonce s := Fin.ofNat _ (label b).2.toNat

theorem nonce (state : Channel.State) (pos : 0 < s.workBits) (fit : s.workBits+7 ≤ 64)
    (i : Nonce s) :
    attempt s (Channel.block state s.workBits (BitVec.ofNat 64 i.val)) = i := by
  have lt : i.val < 2^64 := lt_of_lt_of_le i.isLt (Nat.pow_le_pow_right (by decide) fit)
  rw [attempt,label_nonce _ pos]
  apply Fin.ext
  change (i.val % 2^64) % 2^(s.workBits+7) = i.val
  rw [Nat.mod_eq_of_lt lt,Nat.mod_eq_of_lt i.isLt]

end Format
end Ironwood.Boundary.Simulator.Flow
