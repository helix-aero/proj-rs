-- Written by formal/extract from src/bin/support/dms.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.dms

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

inductive Gen.bin.dms.Direction where
  | Forward
  | Inverse
deriving Inhabited, Repr, DecidableEq
def Gen.bin.dms.Direction.toIdx : Gen.bin.dms.Direction → Int
  | .Forward => 0
  | .Inverse => 1

@[nospecialize] def Gen.bin.dms.direction_of {α : Type} [Num α] (program : String) : Gen.bin.dms.Direction :=
  if (Rs.startsWith program (Rs.pStr "inv")) = true then Gen.bin.dms.Direction.Inverse else Gen.bin.dms.Direction.Forward

@[nospecialize] def Gen.bin.dms.program_name {α : Type} [Num α] (argv : (Array String)) : String :=
  (let argv0 := (Option.map (fun (x__ : String) => x__) (Rs.getO argv 0)).getD ""; (Option.map (fun (name : String) => name) (Rs.fileName argv0)).getD ((fun (_ : Unit) => argv0) ()))

@[nospecialize] def Gen.bin.dms.dmstor {α : Type} [Num α] (text : (Array Int)) : (α × Int) :=
  (Gen.dms.dmstor_with_end (α := α)) text

@[nospecialize] def Gen.bin.dms.RAD_TO_DEG {α : Type} [Num α] : α :=
  (57.29577951308232 : α)

@[nospecialize] def Gen.bin.dms.rtodms {α : Type} [Num α] (value : α) (format : Gen.dms.DmsFormat) (pos : Int) (neg : Int) : String :=
  (let sign := if pos = (0 : Int) then Gen.dms.DmsSign.Minus else (Gen.dms.DmsSign.Hemisphere (Char.ofNat pos.toNat) (Char.ofNat neg.toNat)); (Gen.dms.rtodms (α := α)) value sign format ((2 ^ 64 - 1) : Int))

@[nospecialize] def Gen.bin.dms.non_finite {α : Type} [Num α] (value : α) : (Option String) :=
  if (Num.isNan value) = true then (let text := if (Num.isSignNegative value) = true then "-nan" else "nan"; some text) else (if (Num.isInfinite value) = true then (some (if value > (0.0 : α) then "inf" else "-inf")) else none)

@[nospecialize] def Gen.bin.dms.c_exponent {α : Type} [Num α] (value : α) (precision : Int) : String := Id.run do
  match (Gen.bin.dms.non_finite (α := α)) value with
  | some text =>
    return text
  | _ =>
    pure ()
  let text := Num.expo (Int.toNat precision) value
  let (mantissa, exponent) := (Rs.splitOnce text (Rs.pChar 'e')).getD (text, "0")
  let exponent'1 := (Rs.parseInt (-(2 ^ 31)) (2 ^ 31 - 1) exponent).toOption.getD (0 : Int)
  let sign := if exponent'1 < (0 : Int) then '-' else '+'
  return mantissa ++ "e" ++ (String.singleton sign) ++ (Rs.padLeft 2 '0' (toString (Int.ofNat exponent'1.natAbs)))

@[nospecialize] def Gen.bin.dms.c_fixed {α : Type} [Num α] (value : α) (precision : Int) : String := Id.run do
  match (Gen.bin.dms.non_finite (α := α)) value with
  | some text =>
    return text
  | _ =>
    pure ()
  return Num.fixed (Int.toNat precision) value

@[nospecialize] def Gen.bin.dms.trim_fraction {α : Type} [Num α] (text : String) : String := Id.run do
  if ¬ ((Rs.contains text (Rs.pChar '.')) = true) then
    return text
  return Rs.trimEndMatches (Rs.trimEndMatches text (Rs.pChar '0')) (Rs.pChar '.')

@[nospecialize] def Gen.bin.dms.c_general {α : Type} [Num α] (value : α) (precision : Int) : String := Id.run do
  match (Gen.bin.dms.non_finite (α := α)) value with
  | some text =>
    return text
  | _ =>
    pure ()
  let p := Rs.imax precision (1 : Int)
  let scientific := Num.expo (Int.toNat (p - (1 : Int))) value
  let exponent := ((Rs.splitOnce scientific (Rs.pChar 'e')).bind (fun ((_, e) : (String × String)) => (Rs.parseInt (-(2 ^ 63)) (2 ^ 63 - 1) e).toOption)).getD (0 : Int)
  let p'1 := (if (-(2 ^ 63)) ≤ p ∧ p ≤ (2 ^ 63 - 1) then Except.ok p else Except.error ()).toOption.getD (1 : Int)
  if (exponent < (-4 : Int)) ∨ (exponent ≥ p'1) then
    let (mantissa, exponent'2) := (Rs.splitOnce scientific (Rs.pChar 'e')).getD (scientific, "0")
    let mantissa'3 := (Gen.bin.dms.trim_fraction (α := α)) mantissa
    let exponent'4 := (Rs.parseInt (-(2 ^ 31)) (2 ^ 31 - 1) exponent'2).toOption.getD (0 : Int)
    let sign := if exponent'4 < (0 : Int) then '-' else '+'
    return mantissa'3 ++ "e" ++ (String.singleton sign) ++ (Rs.padLeft 2 '0' (toString (Int.ofNat exponent'4.natAbs)))
  else
    let fixed := (if 0 ≤ ((p'1 - (1 : Int)) - exponent) ∧ ((p'1 - (1 : Int)) - exponent) ≤ (2 ^ 64 - 1) then Except.ok ((p'1 - (1 : Int)) - exponent) else Except.error ()).toOption.getD (0 : Int)
    return (Gen.bin.dms.trim_fraction (α := α)) (Num.fixed (Int.toNat fixed) value)

@[nospecialize] def Gen.bin.dms.field_size {α : Type} [Num α] (digits : String) : (Option Int) :=
  (Rs.parseInt 0 (2 ^ 64 - 1) digits).toOption.filter (fun (size : Int) => decide (size ≤ (1000 : Int)))

@[nospecialize] def Gen.bin.dms.format_number {α : Type} [Num α] (spec : String) (value : α) : (Option String) := do
  let bytes := Rs.bytes spec
  if (Rs.getO bytes 0) ≠ (some (37 : Int)) then
    return (← none)
  let mut i := (1 : Int)
  let plus := decide ((Rs.getO bytes i) = (some (43 : Int)))
  if plus = true then
    i := i + (1 : Int)
  let width_start := i
  for _ in [0:Rs.loopFuel] do
    if ¬ (((Option.map (fun (x__ : Int) => Rs.isDigit x__) (Rs.getO bytes i)).getD false) = true) then break
    i := i + (1 : Int)
  let zero_pad := decide ((Rs.getO bytes width_start) = (some (48 : Int)))
  let mut t'1 : Int := default
  if i > width_start then
    let t'2 ← Rs.getStr spec width_start i
    let t'3 ← (Gen.bin.dms.field_size (α := α)) t'2
    t'1 := t'3
  else
    t'1 := (0 : Int)
  let width := t'1
  let mut precision := (6 : Int)
  if (Rs.getO bytes i) = (some (46 : Int)) then
    i := i + (1 : Int)
    let precision_start := i
    for _ in [0:Rs.loopFuel] do
      if ¬ (((Option.map (fun (x__ : Int) => Rs.isDigit x__) (Rs.getO bytes i)).getD false) = true) then break
      i := i + (1 : Int)
    let mut t'4 : Int := default
    if i > precision_start then
      let t'5 ← Rs.getStr spec precision_start i
      let t'6 ← (Gen.bin.dms.field_size (α := α)) t'5
      t'4 := t'6
    else
      t'4 := (0 : Int)
    precision := t'4
  if (i + (1 : Int)) ≠ (Int.ofNat bytes.size) then
    return (← none)
  let conversion := Rs.idx bytes i
  let upper := Rs.isUpper conversion
  let mut t'7 : String := default
  match Rs.lowerI conversion with
  | 102 =>
    t'7 := (Gen.bin.dms.c_fixed (α := α)) value precision
  | 101 =>
    t'7 := (Gen.bin.dms.c_exponent (α := α)) value precision
  | 103 =>
    t'7 := (Gen.bin.dms.c_general (α := α)) value precision
  | _ =>
    return (← none)
  let body := t'7
  let body'12 := if upper = true then (Rs.upper body) else body
  let body'13 := if (plus = true) ∧ (¬ ((Rs.startsWith body'12 (Rs.pChar '-')) = true)) then ("+" ++ body'12) else body'12
  let length := Rs.slen body'13
  if length ≥ width then
    return (← some body'13)
  let fill := width - length
  if (zero_pad = true) ∧ ((Num.isFinite value) = true) then
    let (sign, digits) := match Rs.stripPrefix body'13 (Rs.pAny #['-', '+']) with | some rest => (Rs.sliceStr body'13 0 (1 : Int), rest) | none => ("", body'13)
    some (sign ++ (Rs.repeatS "0" fill) ++ digits)
  else
    some ((Rs.repeatS " " fill) ++ body'13)

end ProjModel
