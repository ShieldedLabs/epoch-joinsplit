import Security.Experiment
import Spec.RecoveryJoinSplit

/-! A deterministic field RAM. Charge one unit per instruction in the
program (including literals), then one per executed instruction. Input
and output are byte streams. There is no random or oracle instruction. -/
namespace Ironwood.Security
open RecoveryJoinSplit

abbrev Bytes := List UInt8

structure Cost where
  perEntry : ℕ
  fixed : ℕ

def Cost.limit (c : Cost) (entries : ℕ) := c.perEntry * entries + c.fixed

namespace RAM
abbrev Word := BitVec 128
abbrev Reg := BitVec 16

-- X^64 = X^4 + X^3 + X + 1, then Y^2 = X Y + 1. Low half first.
def baseMul (x y : BitVec 64) : BitVec 64 :=
  (List.range 64).foldr (fun i a =>
    (a <<< 1) ^^^ (if a.msb then 0x1b else 0) ^^^ (if y.getLsbD i then x else 0)) 0

def fieldMul (x y : Word) : Word :=
  let a := x.truncate 64
  let b := x.extractLsb' 64 64
  let c := y.truncate 64
  let d := y.extractLsb' 64 64
  let t := baseMul b d
  (baseMul a d ^^^ baseMul b c ^^^ baseMul 2 t) ++ (baseMul a c ^^^ t)

inductive Op where
  | add | sub | xor | and | shl | shr | mul

def Op.apply (x y : Word) : Op → Word
  | .add => x + y
  | .sub => x - y
  | .xor => x ^^^ y
  | .and => x &&& y
  | .shl => x <<< (y.toNat % 128)
  | .shr => x >>> (y.toNat % 128)
  | .mul => fieldMul x y

inductive Instr where
  | set (dst : Reg) (value : Word)
  | op (dst : Reg) (f : Op) (a b : Reg)
  | load (dst page offset : Reg)
  | store (page offset src : Reg)
  | jumpZero (test : Reg) (target : Word)
  | read (dst : Reg)
  | emit (src : Reg)
  | halt

structure State where
  pc : ℕ := 0
  reg : Reg → Word := fun _ => 0
  mem : Word × Word → Word := fun _ => 0
  input : Bytes
  output : Bytes := []

-- Return unused steps and the result. Timeout and invalid jumps fail.
def run (code : List Instr) : ℕ → State → ℕ × Option Bytes
  | 0, _ => (0, none)
  | n+1, s =>
    let r := s.reg
    let next := { s with pc := s.pc + 1 }
    match code[s.pc]? with
    | none => (n, none)
    | some .halt => (n, some s.output.reverse)
    | some (.set i v) => run code n {next with reg := Function.update r i v}
    | some (.op i f a b) => run code n {next with reg := Function.update r i (f.apply (r a) (r b))}
    | some (.load i a b) => run code n {next with reg := Function.update r i (s.mem (r a,r b))}
    | some (.store a b i) => run code n {next with mem := Function.update s.mem (r a,r b) (r i)}
    | some (.jumpZero i j) => run code n (if r i = 0 then {next with pc := j.toNat} else next)
    | some (.read i) =>
      let v := s.input.head?.elim 256 fun b => BitVec.ofNat 128 b.toNat
      run code n {next with input := s.input.tail, reg := Function.update r i v}
    | some (.emit i) => run code n {next with output := (r i).toNat.toUInt8 :: s.output}

end RAM

structure Program (c : Cost) where
  code : List RAM.Instr
  fits : code.length ≤ c.fixed

def Program.execute {c : Cost} (p : Program c) (entries : ℕ) (input : Bytes) :=
  RAM.run p.code (c.limit entries - p.code.length) {input}

def Program.computes {c : Cost} (p : Program c) (entries : ℕ) (input output : Bytes) :=
  (p.execute entries input).2 = some output

def le (width n : ℕ) := (HashBased.le width n).toList
def setupBytes (u : Setup) := (List.ofFn u).flatMap fun w => le 8 w.val
def digestBytes (d : Digest) := le 16 d.1.toNat ++ le 16 d.2.toNat
def historyBytes (h : History) : Bytes :=
  h.flatMap fun ((cv, (a,b), n, len, flags), x, y) =>
    digestBytes cv ++ digestBytes a ++ digestBytes b ++ le 8 n.toNat ++
    le 4 len.toNat ++ le 4 flags.toNat ++ digestBytes x ++ digestBytes y

-- Include full affine coordinates, even for private points.
def pointBytes : Point → Bytes
  | .identity => [0]
  | .affine x y => 1 :: (le 32 x.val ++ le 32 y.val)

def openingBytes (o : Opening) :=
  pointBytes o.gd ++ o.seed.toList ++ le 8 o.value.toNat

def witnessBytes (t : Transfer) : Bytes :=
  t.spendingKey.toList ++ (List.ofFn t.inputs).flatMap (fun i =>
    openingBytes i.toOpening ++ [i.internal.toUInt8] ++ le 32 i.rho.val ++
    le 4 i.position.toNat ++ (List.ofFn i.siblings).flatMap Vector.toList) ++
    (List.ofFn t.outputs).flatMap (fun o => openingBytes o.toOpening ++ pointBytes o.pk)

end Ironwood.Security
