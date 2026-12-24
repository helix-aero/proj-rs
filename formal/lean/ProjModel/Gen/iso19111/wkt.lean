-- Written by formal/extract from src/iso19111/wkt.rs. Do not edit.
import ProjModel.Text
import ProjModel.Gen.iso19111.buildop

set_option linter.unusedVariables false
set_option maxRecDepth 100000

namespace ProjModel

namespace Gen.iso19111.wkt

inductive WktConvention where
  | Wkt2_2015
  | Wkt2_2015Simplified
  | Wkt2_2019
  | Wkt2_2019Simplified
  | Wkt1Gdal
  | Wkt1Esri
deriving Inhabited, Repr, DecidableEq
def WktConvention.toIdx : WktConvention → Int
  | .Wkt2_2015 => 0
  | .Wkt2_2015Simplified => 1
  | .Wkt2_2019 => 2
  | .Wkt2_2019Simplified => 3
  | .Wkt1Gdal => 4
  | .Wkt1Esri => 5

inductive AxisAbbrev where
  | Show
  | Hide
deriving Inhabited, Repr, DecidableEq
def AxisAbbrev.toIdx : AxisAbbrev → Int
  | .Show => 0
  | .Hide => 1

inductive BaseShape where
  | Sphere
  | NotSphere
deriving Inhabited, Repr, DecidableEq
def BaseShape.toIdx : BaseShape → Int
  | .Sphere => 0
  | .NotSphere => 1

inductive EllipsoidalHeightPolicy where
  | Reject
  | AllowAsVertical
deriving Inhabited, Repr, DecidableEq
def EllipsoidalHeightPolicy.toIdx : EllipsoidalHeightPolicy → Int
  | .Reject => 0
  | .AllowAsVertical => 1

inductive LinunitPolicy where
  | Reject
  | Allow
deriving Inhabited, Repr, DecidableEq
def LinunitPolicy.toIdx : LinunitPolicy → Int
  | .Reject => 0
  | .Allow => 1

inductive NodeId where
  | Present
  | Absent
deriving Inhabited, Repr, DecidableEq
def NodeId.toIdx : NodeId → Int
  | .Present => 0
  | .Absent => 1

inductive OutputAxisRule where
  | Yes
  | No
  | Wkt1GdalEpsgStyle
deriving Inhabited, Repr, DecidableEq
def OutputAxisRule.toIdx : OutputAxisRule → Int
  | .Yes => 0
  | .No => 1
  | .Wkt1GdalEpsgStyle => 2

structure OwnerCrs (α : Type) where
  name : String
  squared_eccentricity : (Option α)
deriving Inhabited

inductive WktLines where
  | Multi
  | Single
deriving Inhabited, Repr, DecidableEq
def WktLines.toIdx : WktLines → Int
  | .Multi => 0
  | .Single => 1

inductive WktStrictness where
  | Strict
  | Lenient
deriving Inhabited, Repr, DecidableEq
def WktStrictness.toIdx : WktStrictness → Int
  | .Strict => 0
  | .Lenient => 1

def c_exponent {α : Type} [Num α] (scientific : String) : String := Id.run do
  let .some (mantissa, exponent) := Rs.splitOnce scientific (Rs.pChar 'e')
    | return scientific
  let exponent := (Rs.parseInt (-(2 ^ 31)) (2 ^ 31 - 1) exponent).toOption.getD (0 : Int)
  let sign := if exponent < (0 : Int) then '-' else '+'
  return mantissa ++ "e" ++ (String.singleton sign) ++ (Rs.padLeft 2 '0' (toString (Int.ofNat exponent.natAbs)))

def has_code {α : Type} [Num α] (code : String) : Bool :=
  (!code.isEmpty) && (decide (code ≠ "0"))

def is_integer_code {α : Type} [Num α] (code : String) : Bool :=
  (!code.isEmpty) && ((Rs.chars code).all (fun (ch : Char) => Rs.isDigit (Rs.cp ch)))

def is_iso_8601 {α : Type} [Num α] (text : String) : Bool :=
  (Rs.startsWith text (Rs.pFn (fun (c : Char) => Rs.isDigit (Rs.cp c)))) && (!(Rs.contains text (Rs.pChar ' ')))

def is_number_token {α : Type} [Num α] (text : String) : Bool :=
  (!text.isEmpty) && ((Rs.chars text).all (fun (ch : Char) => (((Rs.isDigit (Rs.cp ch)) || (decide (ch = '.'))) || (decide (ch = '-'))) || (decide (ch = '+'))))

partial def morph_name_to_esri {α : Type} [Num α] (name : String) : String := Id.run do
  for suffix in #["(m)", "(ftUS)", "(E-N)", "(N-E)"] do
    match Rs.stripSuffix name (Rs.pStr suffix) with
    | .some prefix' =>
      let mut morphed := (Gen.iso19111.wkt.morph_name_to_esri (α := α)) prefix'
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

def node_from_ids {α : Type} [Num α] (identifiers : (Array Gen.iso19111.model.Identifier)) : Gen.iso19111.wkt.NodeId :=
  if identifiers.isEmpty = true then Gen.iso19111.wkt.NodeId.Absent else Gen.iso19111.wkt.NodeId.Present

def node_from_text {α : Type} [Num α] (text : String) : Gen.iso19111.wkt.NodeId :=
  if text.isEmpty = true then Gen.iso19111.wkt.NodeId.Absent else Gen.iso19111.wkt.NodeId.Present

end Gen.iso19111.wkt

end ProjModel
