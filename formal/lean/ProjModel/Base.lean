import ProjModel.Num

/-! Derived functions the translated code calls. -/

namespace ProjModel.Rs

variable {α : Type} [Num α]

def tau : α := 2.0 * Num.pi
def fracPi2 : α := Num.pi / 2.0
def fracPi3 : α := Num.pi / 3.0
def fracPi4 : α := Num.pi / 4.0
def fracPi6 : α := Num.pi / 6.0
def fracPi8 : α := Num.pi / 8.0
def frac1Pi : α := 1.0 / Num.pi
def frac2Pi : α := 2.0 / Num.pi
def sqrt2 : α := Num.sqrt 2.0
def frac1Sqrt2 : α := Num.sqrt 0.5
def ln2 : α := Num.ln 2.0
def eulerE : α := Num.exp 1.0
def toRadians (x : α) : α := x * (Num.pi / 180.0)
def toDegrees (x : α) : α := x * (180.0 / Num.pi)

def remEuclid (x y : α) : α :=
  let r := Num.rem x y
  if r < 0.0 then r + Num.abs y else r

def clampF (x lo hi : α) : α := if x < lo then lo else if x > hi then hi else x

def okOr {β ε : Type} (x : Option β) (e : ε) : Except ε β :=
  match x with
  | some v => .ok v
  | none => .error e

def checkedI (lo hi x : Int) : Option Int := if lo ≤ x ∧ x ≤ hi then some x else none

def windowsA {β : Type} (a : Array β) (n : Int) : Array (Array β) :=
  (Array.range (a.size + 1 - n.toNat)).map fun k => a.extract k (k + n.toNat)

def chunksA {β : Type} (a : Array β) (n : Int) : Array (Array β) :=
  (Array.range (a.size / n.toNat)).map fun k => a.extract (k * n.toNat) ((k + 1) * n.toNat)

end ProjModel.Rs

namespace ProjModel.Rs

def isPowerOfTwo (n : Int) : Bool := n > 0 && 2 ^ n.toNat.log2 == n.toNat

/-- Of a positive number. -/
def trailingZeros (n : Int) : Int := Id.run do
  let mut n := n.toNat
  let mut k : Int := 0
  for _ in [0:64] do
    if n % 2 == 1 then break
    n := n / 2
    k := k + 1
  return k

end ProjModel.Rs
