/-!
# The numbers of the translated code

`Num α` lists what the Rust code asks of an `f64`. The translated definitions are generic over it, so
one definition is both run and proved:

* `Num Float` (here) runs it, to compare it with the Rust code (`Oracle.lean`);
* `Num ℝ` (`ProjProofs/Reals.lean`) is the one the theorems are about.

What `ℝ` does not say of the program: rounding, overflow, `NaN`, infinities and signed zeros. The
comparison with the Rust code covers those on the points it runs, not in general.
-/

namespace ProjModel

class Num (α : Type) extends Add α, Sub α, Mul α, Div α, Neg α, LT α, LE α, OfScientific α, Inhabited α where
  decLt : (a b : α) → Decidable (a < b)
  decLe : (a b : α) → Decidable (a ≤ b)
  /-- `==` of `f64`. -/
  eq : α → α → Prop
  decEq : (a b : α) → Decidable (eq a b)
  ofInt : Int → α
  /-- `x as iN`, without the saturation. -/
  toInt : α → Int
  pi : α
  sqrt : α → α
  cbrt : α → α
  exp : α → α
  expM1 : α → α
  ln : α → α
  ln1p : α → α
  log10 : α → α
  sin : α → α
  cos : α → α
  tan : α → α
  asin : α → α
  acos : α → α
  atan : α → α
  atan2 : α → α → α
  sinh : α → α
  cosh : α → α
  tanh : α → α
  asinh : α → α
  acosh : α → α
  atanh : α → α
  hypot : α → α → α
  abs : α → α
  floor : α → α
  ceil : α → α
  /-- Half away from zero, as `f64::round`. -/
  round : α → α
  trunc : α → α
  powf : α → α → α
  powi : α → Int → α
  max : α → α → α
  min : α → α → α
  signum : α → α
  copysign : α → α → α
  /-- `%` of `f64`: the sign of the dividend. -/
  rem : α → α → α
  /-- `mul_add`: one rounding. -/
  fma : α → α → α → α
  isNan : α → Bool
  isFinite : α → Bool
  isInfinite : α → Bool
  isSignNegative : α → Bool
  /-- `{}`: the shortest text that reads back as the same number. -/
  disp : α → String
  /-- `{:.n}`. -/
  fixed : Nat → α → String
  /-- `{:.ne}`. -/
  expo : Nat → α → String
  /-- `f64::from_bits`. -/
  ofBits : Int → α
  toBits : α → Int
  /-- `f32::from_bits`, read as the number it is. -/
  ofBits32 : Int → α
  /-- `x as f32`: one rounding to 24 bits. -/
  toF32 : α → α
  infinity : α
  nan : α
  epsilon : α

instance {α : Type} [Num α] (a b : α) : Decidable (a < b) := Num.decLt a b
instance {α : Type} [Num α] (a b : α) : Decidable (a ≤ b) := Num.decLe a b
instance {α : Type} [Num α] (a b : α) : Decidable (Num.eq a b) := Num.decEq a b

namespace Float'

@[extern "log1p"] opaque log1p : Float → Float
@[extern "expm1"] opaque expm1 : Float → Float
@[extern "hypot"] opaque hypot : Float → Float → Float
@[extern "fmod"] opaque fmod : Float → Float → Float
@[extern "fma"] opaque fma : Float → Float → Float → Float
@[extern "trunc"] opaque trunc : Float → Float
@[extern "copysign"] opaque copysign : Float → Float → Float

/-- The double nearest `n / d`, ties to even: the literals of the Rust source, which `Float.ofScientific`
does not always round to the nearest. -/
def ofRatio (n d : Nat) : Float := Id.run do
  if n == 0 then return 0.0
  let mut e : Int := (n.log2 : Int) - (d.log2 : Int) - 53
  let scaled (e : Int) : Nat × Nat := if e ≥ 0 then (n, d * 2 ^ e.toNat) else (n * 2 ^ (-e).toNat, d)
  if (scaled e).1 / (scaled e).2 ≥ 2 ^ 53 then e := e + 1
  if (scaled e).1 / (scaled e).2 < 2 ^ 52 then e := e - 1
  if e < -1074 then e := -1074
  let (a, b) := scaled e
  let q := a / b
  let r := a % b
  let q := if 2 * r > b || (2 * r == b && q % 2 == 1) then q + 1 else q
  return (Float.ofNat q).scaleB e

def ofSci (m : Nat) (neg : Bool) (e : Nat) : Float :=
  if neg then ofRatio m (10 ^ e) else ofRatio (m * 10 ^ e) 1

/-- `__powidf2`: what `f64::powi` compiles to. -/
def powi (x : Float) (n : Int) : Float := Id.run do
  let mut b := n.natAbs
  let mut a := x
  let mut r := 1.0
  while b > 0 do
    if b % 2 == 1 then r := r * a
    b := b / 2
    if b > 0 then a := a * a
  return if n < 0 then 1.0 / r else r

def toInt (x : Float) : Int :=
  if x.isNaN then 0
  else if x ≥ 0 then (if x < 9.2e18 then (x.floor.toUInt64.toNat : Int) else 2 ^ 64)
  else (if x > -9.2e18 then -((-x).floor.toUInt64.toNat : Int) else -(2 ^ 64))

/-- `|x|` as `n / d`. -/
def ratio (x : Float) : Nat × Nat :=
  let b := x.toBits
  let e := ((b >>> 52) &&& 0x7FF).toNat
  let f := (b &&& 0xFFFFFFFFFFFFF).toNat
  let (m, p) : Nat × Int := if e == 0 then (f, -1074) else (f + 2 ^ 52, (e : Int) - 1075)
  if p ≥ 0 then (m * 2 ^ p.toNat, 1) else (m, 2 ^ (-p).toNat)

def isNeg (x : Float) : Bool := x.toBits >>> 63 == 1

def zeros (n : Nat) : String := String.ofList (List.replicate n '0')

/-- `n / d` rounded to an integer, ties to even. -/
def roundEven (n d : Nat) : Nat :=
  let q := n / d
  let r := n % d
  if 2 * r > d || (2 * r == d && q % 2 == 1) then q + 1 else q

/-- `digits` with the point `places` from the right. -/
def point (digits places : Nat) : String :=
  let s := toString digits
  let s := zeros (places + 1 - s.length) ++ s
  if places == 0 then s
  else (s.take (s.length - places)).toString ++ "." ++ (s.drop (s.length - places)).toString

def special (x : Float) : Option String :=
  if x.isNaN then some "NaN" else if x.isInf then some (if isNeg x then "-inf" else "inf") else none

def fixed (places : Nat) (x : Float) : String :=
  match special x with
  | some s => s
  | none =>
    let (n, d) := ratio x
    (if isNeg x then "-" else "") ++ point (roundEven (n * 10 ^ places) d) places

/-- The exponent `e` with `10^e ≤ n / d < 10^(e+1)`. -/
def exp10 (n d : Nat) : Int := Id.run do
  let mut e : Int := (((n.log2 : Int) - (d.log2 : Int)) * 30103) / 100000
  let le (e : Int) : Bool := if e ≥ 0 then d * 10 ^ e.toNat ≤ n else d ≤ n * 10 ^ (-e).toNat
  while le (e + 1) do e := e + 1
  while !(le e) do e := e - 1
  return e

/-- `places + 1` digits of `n / d` and their exponent. -/
def sig (places : Nat) (n d : Nat) : Nat × Int :=
  let e := exp10 n d
  let k := (places : Int) - e
  let m := if k ≥ 0 then roundEven (n * 10 ^ k.toNat) d else roundEven n (d * 10 ^ (-k).toNat)
  if m == 10 ^ (places + 1) then (10 ^ places, e + 1) else (m, e)

def expo (places : Nat) (x : Float) : String :=
  match special x with
  | some s => s
  | none =>
    let (n, d) := ratio x
    let (m, e) := if n == 0 then (0, 0) else sig places n d
    (if isNeg x then "-" else "") ++ point m places ++ "e" ++ toString e

def disp (x : Float) : String :=
  match special x with
  | some s => s
  | none => Id.run do
    let sign := if isNeg x then "-" else ""
    let (n, d) := ratio x
    if n == 0 then return sign ++ "0"
    for places in [0:17] do
      let (m, e) := sig places n d
      let k := e - places
      let y := if k ≥ 0 then ofRatio (m * 10 ^ k.toNat) 1 else ofRatio m (10 ^ (-k).toNat)
      if y == x.abs || places == 16 then
        return sign ++ (if k ≥ 0 then toString (m * 10 ^ k.toNat) else point m (-k).toNat)
    return sign

end Float'

open Float' in
instance : Num Float where
  ofScientific := ofSci
  default := 0.0
  decLt a b := inferInstanceAs (Decidable (a < b))
  decLe a b := inferInstanceAs (Decidable (a ≤ b))
  eq a b := (a == b) = true
  decEq a b := inferInstanceAs (Decidable ((a == b) = true))
  ofInt := Float.ofInt
  toInt := toInt
  pi := Float.ofBits 0x400921FB54442D18
  sqrt := Float.sqrt
  cbrt := Float.cbrt
  exp := Float.exp
  expM1 := expm1
  ln := Float.log
  ln1p := log1p
  log10 := Float.log10
  sin := Float.sin
  cos := Float.cos
  tan := Float.tan
  asin := Float.asin
  acos := Float.acos
  atan := Float.atan
  atan2 := Float.atan2
  sinh := Float.sinh
  cosh := Float.cosh
  tanh := Float.tanh
  asinh := Float.asinh
  acosh := Float.acosh
  atanh := Float.atanh
  hypot := hypot
  abs := Float.abs
  floor := Float.floor
  ceil := Float.ceil
  round := Float.round
  trunc := trunc
  powf := Float.pow
  powi := powi
  max a b := if a.isNaN then b else if b.isNaN then a else if a < b then b else a
  min a b := if a.isNaN then b else if b.isNaN then a else if b < a then b else a
  signum a := if a.isNaN then a else copysign 1.0 a
  copysign := copysign
  rem := fmod
  fma := fma
  isNan := Float.isNaN
  isFinite := Float.isFinite
  isInfinite := Float.isInf
  isSignNegative a := a.toBits >>> 63 == 1
  disp := disp
  fixed := fixed
  expo := expo
  infinity := 1.0 / 0.0
  nan := 0.0 / 0.0
  epsilon := Float.ofBits 0x3CB0000000000000
  ofBits n := Float.ofBits n.toNat.toUInt64
  toBits x := x.toBits.toNat
  ofBits32 n := (Float32.ofBits n.toNat.toUInt32).toFloat
  toF32 x := x.toFloat32.toFloat

/-! What the Rust operators and methods become, apart from `Num`. -/

namespace Rs

variable {α : Type} [Num α]

def imin (a b : Int) : Int := min a b
def imax (a b : Int) : Int := max a b

/-- `x as iN` or `x as uN` of an `f64`: truncated, then saturated. -/
def satInt (lo hi : Int) (x : α) : Int :=
  let i := Num.toInt x
  if i < lo then lo else if hi < i then hi else i

/-- `x as uN` between integers: modulo `2^N`. -/
def wrapU (bits : Nat) (x : Int) : Int := x % (2 ^ bits : Int)

/-- `x as iN` between integers. -/
def wrapI (bits : Nat) (x : Int) : Int :=
  let y := x % (2 ^ bits : Int)
  if y ≥ 2 ^ (bits - 1) then y - 2 ^ bits else y

/-- `a[i]`. A Rust index out of bounds panics; here it reads the default value, so a theorem that needs
the bound states it. -/
def idx {β : Type} [Inhabited β] (a : Array β) (i : Int) : β := a.getD i.toNat default

def setIdx {β : Type} (a : Array β) (i : Int) (v : β) : Array β := a.setIfInBounds i.toNat v

/-- `lo..hi`. -/
def rangeI (lo hi : Int) : Array Int := (Array.range (hi - lo).toNat).map fun (k : Nat) => lo + k

def slice {β : Type} (a : Array β) (lo hi : Int) : Array β := a.extract lo.toNat hi.toNat

def sumF (a : Array α) : α := a.foldl (fun s x => s + x) (Num.ofInt 0)

def bitAnd (a b : Int) : Int := Int.ofNat (a.toNat &&& b.toNat)
def bitOr (a b : Int) : Int := Int.ofNat (a.toNat ||| b.toNat)
def bitXor (a b : Int) : Int := Int.ofNat (a.toNat ^^^ b.toNat)
def shl (a b : Int) : Int := a * 2 ^ b.toNat
def shr (a b : Int) : Int := a / 2 ^ b.toNat

/-- Rounds of a Rust `while` or `loop`: the model stops there, the program does not. -/
def loopFuel : Nat := 1000000

end Rs

end ProjModel
