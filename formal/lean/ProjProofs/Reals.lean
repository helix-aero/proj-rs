import Mathlib
import ProjModel.Base

/-!
# The model over `ℝ`

`Num ℝ` reads the translated code as mathematics. What `f64` has and `ℝ` has not (`NaN`, infinities, the text
of a number, its bits) is `opaque`: no theorem can use its value.
-/

namespace ProjModel

noncomputable section

namespace Real'

opaque infinity : ℝ
opaque nan : ℝ
opaque text : Nat → Nat → ℝ → String
opaque toBits : ℝ → Int

def cbrt (x : ℝ) : ℝ := SignType.sign x * |x| ^ (1 / 3 : ℝ)

def trunc (x : ℝ) : ℝ := if 0 ≤ x then (⌊x⌋ : ℝ) else (⌈x⌉ : ℝ)

def round (x : ℝ) : ℝ := if 0 ≤ x then (⌊x + 1 / 2⌋ : ℝ) else (⌈x - 1 / 2⌉ : ℝ)

def copysign (a b : ℝ) : ℝ := if b < 0 then -|a| else |a|

/-- The finite numbers of IEEE 754 with `f` fraction bits and the exponent bias `bias`. -/
def ofBits (f bias : Nat) (n : Int) : ℝ :=
  let n := n.toNat
  let m := n % 2 ^ f
  let e := n / 2 ^ f % (2 * bias + 2)
  let s : ℝ := if n / 2 ^ f / (2 * bias + 2) % 2 = 1 then -1 else 1
  if e = 0 then s * m * 2 ^ (1 - (bias : ℤ) - f) else s * (m + 2 ^ f) * 2 ^ ((e : ℤ) - bias - f)

end Real'

open Real' Classical in
instance : Num ℝ where
  decLt _ _ := inferInstance
  decLe _ _ := inferInstance
  eq a b := a = b
  decEq _ _ := inferInstance
  ofInt n := n
  toInt x := if 0 ≤ x then ⌊x⌋ else ⌈x⌉
  pi := Real.pi
  sqrt := Real.sqrt
  cbrt := cbrt
  exp := Real.exp
  expM1 x := Real.exp x - 1
  ln := Real.log
  ln1p x := Real.log (1 + x)
  log10 := Real.logb 10
  sin := Real.sin
  cos := Real.cos
  tan := Real.tan
  asin := Real.arcsin
  acos := Real.arccos
  atan := Real.arctan
  atan2 y x := Complex.arg ⟨x, y⟩
  sinh := Real.sinh
  cosh := Real.cosh
  tanh := Real.tanh
  asinh := Real.arsinh
  acosh x := Real.log (x + √(x ^ 2 - 1))
  atanh x := Real.log ((1 + x) / (1 - x)) / 2
  hypot a b := √(a ^ 2 + b ^ 2)
  abs := abs
  floor x := ⌊x⌋
  ceil x := ⌈x⌉
  round := round
  trunc := trunc
  powf a b := a ^ b
  powi a n := a ^ n
  max := max
  min := min
  signum x := if x < 0 then -1 else 1
  copysign := copysign
  rem a b := a - b * trunc (a / b)
  fma a b c := a * b + c
  isNan _ := false
  isFinite _ := true
  isInfinite _ := false
  isSignNegative x := decide (x < 0)
  disp := text 0 0
  fixed := text 1
  expo := text 2
  infinity := infinity
  nan := nan
  epsilon := 2 ^ (-52 : ℤ)
  ofBits := ofBits 52 1023
  toBits := toBits
  ofBits32 := ofBits 23 127
  toF32 := id

/-! The fields, as `simp` sees them. -/

section unfold
variable (a b c : ℝ) (n : Int)
@[simp] theorem num_eq : Num.eq a b ↔ a = b := Iff.rfl
@[simp] theorem num_ofInt : (Num.ofInt n : ℝ) = n := rfl
@[simp] theorem num_pi : (Num.pi : ℝ) = Real.pi := rfl
@[simp] theorem num_sqrt : Num.sqrt a = √a := rfl
@[simp] theorem num_exp : Num.exp a = Real.exp a := rfl
@[simp] theorem num_expM1 : Num.expM1 a = Real.exp a - 1 := rfl
@[simp] theorem num_ln : Num.ln a = Real.log a := rfl
@[simp] theorem num_ln1p : Num.ln1p a = Real.log (1 + a) := rfl
@[simp] theorem num_sin : Num.sin a = Real.sin a := rfl
@[simp] theorem num_cos : Num.cos a = Real.cos a := rfl
@[simp] theorem num_tan : Num.tan a = Real.tan a := rfl
@[simp] theorem num_asin : Num.asin a = Real.arcsin a := rfl
@[simp] theorem num_acos : Num.acos a = Real.arccos a := rfl
@[simp] theorem num_atan : Num.atan a = Real.arctan a := rfl
@[simp] theorem num_atan2 : Num.atan2 a b = Complex.arg ⟨b, a⟩ := rfl
@[simp] theorem num_sinh : Num.sinh a = Real.sinh a := rfl
@[simp] theorem num_cosh : Num.cosh a = Real.cosh a := rfl
@[simp] theorem num_tanh : Num.tanh a = Real.tanh a := rfl
@[simp] theorem num_asinh : Num.asinh a = Real.arsinh a := rfl
@[simp] theorem num_hypot : Num.hypot a b = √(a ^ 2 + b ^ 2) := rfl
@[simp] theorem num_abs : Num.abs a = |a| := rfl
@[simp] theorem num_floor : (Num.floor a : ℝ) = ⌊a⌋ := rfl
@[simp] theorem num_powf : Num.powf a b = a ^ b := rfl
@[simp] theorem num_powi : Num.powi a n = a ^ n := rfl
@[simp] theorem num_max : Num.max a b = max a b := rfl
@[simp] theorem num_min : Num.min a b = min a b := rfl
@[simp] theorem num_copysign : Num.copysign a b = if b < 0 then -|a| else |a| := rfl
@[simp] theorem num_signum : Num.signum a = if a < 0 then -1 else 1 := rfl
@[simp] theorem num_fma : Num.fma a b c = a * b + c := rfl
@[simp] theorem num_isNan : Num.isNan a = false := rfl
@[simp] theorem num_isFinite : Num.isFinite a = true := rfl
@[simp] theorem num_isInfinite : Num.isInfinite a = false := rfl
end unfold

@[simp] theorem num_ofScientific (m : Nat) (s : Bool) (e : Nat) :
    (@OfScientific.ofScientific ℝ Num.toOfScientific m s e) = (OfScientific.ofScientific m s e : ℝ) := rfl

theorem fracPi2_real : (Rs.fracPi2 : ℝ) = Real.pi / 2 := by
  show Real.pi / (2.0 : ℝ) = Real.pi / 2
  norm_num

/-- `<` and the operators of `Num ℝ` are those of Mathlib: the theorems below can use both. -/
example (a b : ℝ) : (@LT.lt ℝ Num.toLT a b) = (a < b) := rfl
example (a b : ℝ) : (@HAdd.hAdd ℝ ℝ ℝ (@instHAdd ℝ Num.toAdd) a b) = a + b := rfl

end

end ProjModel
