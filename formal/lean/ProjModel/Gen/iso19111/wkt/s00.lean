-- Written by formal/extract from src/iso19111/wkt.rs. Do not edit.
import ProjModel.World

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.iso19111.wkt.c_exponent {α : Type} [Num α] (scientific : String) : String := Id.run do
  let some (mantissa, exponent) := Rs.splitOnce scientific (Rs.pChar 'e')
    | return scientific
  let exponent'1 := (Rs.parseInt (-(2 ^ 31)) (2 ^ 31 - 1) exponent).toOption.getD (0 : Int)
  let sign := if exponent'1 < (0 : Int) then '-' else '+'
  return mantissa ++ "e" ++ (String.singleton sign) ++ (Rs.padLeft 2 '0' (toString (Int.ofNat exponent'1.natAbs)))

@[nospecialize] def Gen.iso19111.wkt.strip_fixed {α : Type} [Num α] (text : String) : String := Id.run do
  let mut text := text
  if (Rs.contains text (Rs.pChar '.')) = true then
    for _ in [0:Rs.loopFuel] do
      if ¬ ((Rs.endsWith text (Rs.pChar '0')) = true) then break
      let t'1 := (Rs.chars text).back?
      text := String.ofList text.toList.dropLast
    if (Rs.endsWith text (Rs.pChar '.')) = true then
      let t'2 := (Rs.chars text).back?
      text := String.ofList text.toList.dropLast
  return text

@[nospecialize] def Gen.iso19111.wkt.strip_trailing_zeros {α : Type} [Num α] (text : String) : String := Id.run do
  let mut text := text
  let split := Rs.find text (Rs.pAny #['e', 'E'])
  match split with
  | some index =>
    let exponent := Rs.sliceStr text index (Rs.slen text)
    let mut mantissa := Rs.sliceStr text 0 index
    let t'3 := Gen.iso19111.wkt.strip_fixed (α := α) mantissa
    mantissa := t'3
    text := ""
    text := text ++ mantissa
    text := text ++ exponent
  | _ =>
    let t'6 := Gen.iso19111.wkt.strip_fixed (α := α) text
    text := t'6
  return text

@[nospecialize] def Gen.iso19111.wkt.format_g {α : Type} [Num α] (value : α) (precision : Int) : String := Id.run do
  let precision'1 := Rs.imax precision (1 : Int)
  let negative := Num.isSignNegative value
  let abs := Num.abs value
  let exp_digits := precision'1 - (1 : Int)
  let scientific := Num.expo (Int.toNat exp_digits) abs
  let exponent := ((Rs.getO (Rs.split scientific (Rs.pChar 'e')) (1 : Int)).bind (fun (text : String) => (Rs.parseInt (-(2 ^ 31)) (2 ^ 31 - 1) text).toOption)).getD (0 : Int)
  let mut body := if (exponent < (-4 : Int)) ∨ (exponent ≥ ((if (-(2 ^ 31)) ≤ precision'1 ∧ precision'1 ≤ (2 ^ 31 - 1) then Except.ok precision'1 else Except.error ()).toOption.getD ((2 ^ 31 - 1) : Int))) then ((Gen.iso19111.wkt.c_exponent (α := α)) scientific) else (let fraction := Rs.imax ((((if (-(2 ^ 31)) ≤ precision'1 ∧ precision'1 ≤ (2 ^ 31 - 1) then Except.ok precision'1 else Except.error ()).toOption.getD (15 : Int)) - (1 : Int)) - exponent) (0 : Int); let fraction'2 := (if 0 ≤ fraction ∧ fraction ≤ (2 ^ 64 - 1) then Except.ok fraction else Except.error ()).toOption.getD (0 : Int); Num.fixed (Int.toNat fraction'2) abs)
  let t'4 := Gen.iso19111.wkt.strip_trailing_zeros (α := α) body
  body := t'4
  if negative = true then
    let mut signed := "-"
    signed := signed ++ body
    return signed
  else
    return body

inductive Gen.iso19111.wkt.WktStrictness where
  | Strict
  | Lenient
deriving Inhabited, Repr, DecidableEq
def Gen.iso19111.wkt.WktStrictness.toIdx : Gen.iso19111.wkt.WktStrictness → Int
  | .Strict => 0
  | .Lenient => 1

inductive Gen.iso19111.wkt.WktConvention where
  | Wkt2_2015
  | Wkt2_2015Simplified
  | Wkt2_2019
  | Wkt2_2019Simplified
  | Wkt1Gdal
  | Wkt1Esri
deriving Inhabited, Repr, DecidableEq
def Gen.iso19111.wkt.WktConvention.toIdx : Gen.iso19111.wkt.WktConvention → Int
  | .Wkt2_2015 => 0
  | .Wkt2_2015Simplified => 1
  | .Wkt2_2019 => 2
  | .Wkt2_2019Simplified => 3
  | .Wkt1Gdal => 4
  | .Wkt1Esri => 5

inductive Gen.iso19111.wkt.OutputAxisRule where
  | Yes
  | No
  | Wkt1GdalEpsgStyle
deriving Inhabited, Repr, DecidableEq
def Gen.iso19111.wkt.OutputAxisRule.toIdx : Gen.iso19111.wkt.OutputAxisRule → Int
  | .Yes => 0
  | .No => 1
  | .Wkt1GdalEpsgStyle => 2

inductive Gen.iso19111.wkt.NodeId where
  | Present
  | Absent
deriving Inhabited, Repr, DecidableEq
def Gen.iso19111.wkt.NodeId.toIdx : Gen.iso19111.wkt.NodeId → Int
  | .Present => 0
  | .Absent => 1

@[nospecialize] def Gen.iso19111.wkt.is_integer_code {α : Type} [Num α] (code : String) : Bool :=
  (!code.isEmpty) && ((Rs.chars code).all (fun (ch : Char) => Rs.isDigit (Rs.cp ch)))

@[nospecialize] def Gen.iso19111.wkt.node_from_text {α : Type} [Num α] (text : String) : Gen.iso19111.wkt.NodeId :=
  if text.isEmpty = true then Gen.iso19111.wkt.NodeId.Absent else Gen.iso19111.wkt.NodeId.Present

@[nospecialize] def Gen.iso19111.wkt.is_number_token {α : Type} [Num α] (text : String) : Bool :=
  (!text.isEmpty) && ((Rs.chars text).all (fun (ch : Char) => (((Rs.isDigit (Rs.cp ch)) || (decide (ch = '.'))) || (decide (ch = '-'))) || (decide (ch = '+'))))

inductive Gen.iso19111.wkt.BaseShape where
  | Sphere
  | NotSphere
deriving Inhabited, Repr, DecidableEq
def Gen.iso19111.wkt.BaseShape.toIdx : Gen.iso19111.wkt.BaseShape → Int
  | .Sphere => 0
  | .NotSphere => 1

@[nospecialize] def Gen.iso19111.wkt.has_code {α : Type} [Num α] (code : String) : Bool :=
  (!code.isEmpty) && (decide (code ≠ "0"))

@[nospecialize] def Gen.iso19111.wkt.canonical_name {α : Type} [Num α] (name : String) : String :=
  String.ofList (((Rs.chars name).filter (fun (ch : Char) => !(decide ((ch = ' ') ∨ (ch = '_') ∨ (ch = '-') ∨ (ch = '/') ∨ (ch = '{') ∨ (ch = '}'))))).flatMap (fun (ch : Char) => #[Rs.lowerU ch])).toList

@[nospecialize] def Gen.iso19111.wkt.names_match {α : Type} [Num α] (left : String) (right : String) : Bool :=
  decide (((Gen.iso19111.wkt.canonical_name (α := α)) left) = ((Gen.iso19111.wkt.canonical_name (α := α)) right))

structure Gen.iso19111.wkt.OwnerCrs (α : Type) where
  name : String
  squared_eccentricity : (Option α)
deriving Inhabited

inductive Gen.iso19111.wkt.AxisAbbrev where
  | Show
  | Hide
deriving Inhabited, Repr, DecidableEq
def Gen.iso19111.wkt.AxisAbbrev.toIdx : Gen.iso19111.wkt.AxisAbbrev → Int
  | .Show => 0
  | .Hide => 1

@[nospecialize] def Gen.iso19111.wkt.morph_name_to_esri.once {α : Type} [Num α] (rec' : ∀ (name : String), String) (name : String) : String := Id.run do
  for suffix in #["(m)", "(ftUS)", "(E-N)", "(N-E)"] do
    match Rs.stripSuffix name (Rs.pStr suffix) with
    | some prefix' =>
      let mut morphed := (rec') prefix'
      morphed := morphed ++ suffix
      return morphed
    | _ =>
      pure ()
  let mut out : String := ""
  let mut underscore := false
  for ch in Rs.chars name do
    if ((ch = '+') ∨ (ch = '-')) ∨ ((Rs.isAlnum (Rs.cp ch)) = true) then
      if (underscore = true) ∧ (¬ (out.isEmpty = true)) then
        out := out.push '_'
      out := out.push ch
      underscore := false
    else
      underscore := true
  return out

@[nospecialize] def Gen.iso19111.wkt.morph_name_to_esri.deep {α : Type} [Num α] (n : Nat) : ∀ (name : String), String :=
  match n with
  | 0 => fun name => default
  | n + 1 => fun name => Gen.iso19111.wkt.morph_name_to_esri.once (α := α) (Gen.iso19111.wkt.morph_name_to_esri.deep (α := α) n) name

@[nospecialize] def Gen.iso19111.wkt.morph_name_to_esri {α : Type} [Num α] (name : String) : String :=
  Gen.iso19111.wkt.morph_name_to_esri.once (α := α) (Gen.iso19111.wkt.morph_name_to_esri.deep (α := α) Rs.loopFuel) name

@[nospecialize] def Gen.iso19111.wkt.is_iso_8601 {α : Type} [Num α] (text : String) : Bool :=
  (Rs.startsWith text (Rs.pFn (fun (c : Char) => Rs.isDigit (Rs.cp c)))) && (!(Rs.contains text (Rs.pChar ' ')))

inductive Gen.iso19111.wkt.EllipsoidalHeightPolicy where
  | Reject
  | AllowAsVertical
deriving Inhabited, Repr, DecidableEq
def Gen.iso19111.wkt.EllipsoidalHeightPolicy.toIdx : Gen.iso19111.wkt.EllipsoidalHeightPolicy → Int
  | .Reject => 0
  | .AllowAsVertical => 1

inductive Gen.iso19111.wkt.LinunitPolicy where
  | Reject
  | Allow
deriving Inhabited, Repr, DecidableEq
def Gen.iso19111.wkt.LinunitPolicy.toIdx : Gen.iso19111.wkt.LinunitPolicy → Int
  | .Reject => 0
  | .Allow => 1

inductive Gen.iso19111.wkt.WktLines where
  | Multi
  | Single
deriving Inhabited, Repr, DecidableEq
def Gen.iso19111.wkt.WktLines.toIdx : Gen.iso19111.wkt.WktLines → Int
  | .Multi => 0
  | .Single => 1

end ProjModel
