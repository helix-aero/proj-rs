-- Written by formal/extract from src/iso19111/wkt.rs. Do not edit.
import ProjModel.Text
import ProjModel.Gen.context

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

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

inductive Gen.iso19111.wkt.AxisAbbrev where
  | Show
  | Hide
deriving Inhabited, Repr, DecidableEq
def Gen.iso19111.wkt.AxisAbbrev.toIdx : Gen.iso19111.wkt.AxisAbbrev → Int
  | .Show => 0
  | .Hide => 1

inductive Gen.iso19111.wkt.BaseShape where
  | Sphere
  | NotSphere
deriving Inhabited, Repr, DecidableEq
def Gen.iso19111.wkt.BaseShape.toIdx : Gen.iso19111.wkt.BaseShape → Int
  | .Sphere => 0
  | .NotSphere => 1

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

inductive Gen.iso19111.wkt.NodeId where
  | Present
  | Absent
deriving Inhabited, Repr, DecidableEq
def Gen.iso19111.wkt.NodeId.toIdx : Gen.iso19111.wkt.NodeId → Int
  | .Present => 0
  | .Absent => 1

inductive Gen.iso19111.wkt.OutputAxisRule where
  | Yes
  | No
  | Wkt1GdalEpsgStyle
deriving Inhabited, Repr, DecidableEq
def Gen.iso19111.wkt.OutputAxisRule.toIdx : Gen.iso19111.wkt.OutputAxisRule → Int
  | .Yes => 0
  | .No => 1
  | .Wkt1GdalEpsgStyle => 2

structure Gen.iso19111.wkt.OwnerCrs (α : Type) where
  name : String
  squared_eccentricity : (Option α)
deriving Inhabited

inductive Gen.iso19111.wkt.WktLines where
  | Multi
  | Single
deriving Inhabited, Repr, DecidableEq
def Gen.iso19111.wkt.WktLines.toIdx : Gen.iso19111.wkt.WktLines → Int
  | .Multi => 0
  | .Single => 1

inductive Gen.iso19111.wkt.WktStrictness where
  | Strict
  | Lenient
deriving Inhabited, Repr, DecidableEq
def Gen.iso19111.wkt.WktStrictness.toIdx : Gen.iso19111.wkt.WktStrictness → Int
  | .Strict => 0
  | .Lenient => 1

def Gen.iso19111.wkt.base_angular_unit {α : Type} [Num α] (crs : (Gen.iso19111.model.GeodeticCRS α)) : (Gen.iso19111.model.UnitOfMeasure α) :=
  (let axes := match crs with | Gen.iso19111.model.GeodeticCRS.Geographic crs'1 => Gen.iso19111.model.EllipsoidalCS.axes' (α := α) crs'1.coordinate_system | Gen.iso19111.model.GeodeticCRS.Geocentric crs'2 => Gen.iso19111.model.CartesianCS.axes' (α := α) crs'2.coordinate_system | Gen.iso19111.model.GeodeticCRS.Spherical crs'3 => Gen.iso19111.model.SphericalCS.axes' (α := α) crs'3.coordinate_system; (Option.map (fun (axis : (Gen.iso19111.model.Axis α)) => Gen.iso19111.model.Axis.unit' (α := α) axis) (Rs.getO axes 0)).getD (Gen.iso19111.model.UnitOfMeasure.degree (α := α)))

def Gen.iso19111.wkt.c_exponent {α : Type} [Num α] (scientific : String) : String := Id.run do
  let .some (mantissa, exponent) := Rs.splitOnce scientific (Rs.pChar 'e')
    | return scientific
  let exponent'1 := (Rs.parseInt (-(2 ^ 31)) (2 ^ 31 - 1) exponent).toOption.getD (0 : Int)
  let sign := if exponent'1 < (0 : Int) then '-' else '+'
  return mantissa ++ "e" ++ (String.singleton sign) ++ (Rs.padLeft 2 '0' (toString (Int.ofNat exponent'1.natAbs)))

def Gen.iso19111.wkt.geodetic_meridian {α : Type} [Num α] (datum : (Option (Gen.iso19111.model.GeodeticReferenceFrame α))) (ensemble : (Option (Gen.iso19111.model.DatumEnsemble α))) : (Option (Gen.iso19111.model.PrimeMeridian α)) := Id.run do
  match datum with
  | .some datum'1 =>
    return some (Gen.iso19111.model.GeodeticReferenceFrame.prime_meridian' (α := α) datum'1)
  | _ =>
    pure ()
  return ensemble.bind (fun (ensemble'2 : (Gen.iso19111.model.DatumEnsemble α)) => (Gen.iso19111.model.DatumEnsemble.members' (α := α) ensemble'2).findSome? (fun (member : (Gen.iso19111.model.Datum α)) => match member with | Gen.iso19111.model.Datum.Geodetic frame => some (Gen.iso19111.model.GeodeticReferenceFrame.prime_meridian' (α := α) frame) | _ => none))

def Gen.iso19111.wkt.geographic_without_height {α : Type} [Num α] (crs : (Gen.iso19111.model.GeographicCRS α)) : (Gen.iso19111.model.GeographicCRS α) := Id.run do
  let mut flat := crs
  flat := ({ flat with coordinate_system := ({ flat.coordinate_system with axes := Rs.slice flat.coordinate_system.axes 0 (2 : Int) } : (Gen.iso19111.model.EllipsoidalCS α)) } : (Gen.iso19111.model.GeographicCRS α))
  flat := ({ flat with identified := ({ flat.identified with allow_non_conformant_wkt1 := false } : (Gen.iso19111.model.Identified α)) } : (Gen.iso19111.model.GeographicCRS α))
  flat := ({ flat with identified := ({ flat.identified with original_compound := none } : (Gen.iso19111.model.Identified α)) } : (Gen.iso19111.model.GeographicCRS α))
  return flat

def Gen.iso19111.wkt.has_code {α : Type} [Num α] (code : String) : Bool :=
  (!code.isEmpty) && (decide (code ≠ "0"))

def Gen.iso19111.wkt.inverted_method {α : Type} [Num α] (method : (Gen.iso19111.model.OperationMethod α)) : (Gen.iso19111.model.OperationMethod α) :=
  ({ name := "Inverse of " ++ method.name, code_space := "INVERSE(" ++ method.code_space ++ ")", code := method.code, parameters := method.parameters } : (Gen.iso19111.model.OperationMethod α))

def Gen.iso19111.wkt.is_integer_code {α : Type} [Num α] (code : String) : Bool :=
  (!code.isEmpty) && ((Rs.chars code).all (fun (ch : Char) => Rs.isDigit (Rs.cp ch)))

def Gen.iso19111.wkt.is_iso_8601 {α : Type} [Num α] (text : String) : Bool :=
  (Rs.startsWith text (Rs.pFn (fun (c : Char) => Rs.isDigit (Rs.cp c)))) && (!(Rs.contains text (Rs.pChar ' ')))

def Gen.iso19111.wkt.is_number_token {α : Type} [Num α] (text : String) : Bool :=
  (!text.isEmpty) && ((Rs.chars text).all (fun (ch : Char) => (((Rs.isDigit (Rs.cp ch)) || (decide (ch = '.'))) || (decide (ch = '-'))) || (decide (ch = '+'))))

partial def Gen.iso19111.wkt.morph_name_to_esri {α : Type} [Num α] (name : String) : String := Id.run do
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

def Gen.iso19111.wkt.node_from_ids {α : Type} [Num α] (identifiers : (Array Gen.iso19111.model.Identifier)) : Gen.iso19111.wkt.NodeId :=
  if identifiers.isEmpty = true then Gen.iso19111.wkt.NodeId.Absent else Gen.iso19111.wkt.NodeId.Present

def Gen.iso19111.wkt.node_from_text {α : Type} [Num α] (text : String) : Gen.iso19111.wkt.NodeId :=
  if text.isEmpty = true then Gen.iso19111.wkt.NodeId.Absent else Gen.iso19111.wkt.NodeId.Present

def Gen.iso19111.wkt.omitted_zero_parameter {α : Type} [Num α] (conversion : (Gen.iso19111.model.Conversion α)) (parameter : (Gen.iso19111.model.Parameter α)) : Bool :=
  (let zero := match parameter.value with | Gen.iso19111.model.ParameterValue.Measure measure => (if (Num.eq (Gen.iso19111.model.Measure.si_value (α := α) measure) (0.0 : α)) then true else (match parameter.value with | _ => false)) | _ => (match parameter.value with | _ => false); match (conversion.method.code, parameter.code) with | ("1028", "8801") | ("1029", "8801") => zero | ("9838", "8806") | ("9838", "8807") => zero | _ => false)

def Gen.iso19111.wkt.parameter_number {α : Type} [Num α] (conversion : (Gen.iso19111.model.Conversion α)) (code : String) : (Except Gen.iso19111.model.FactoryError α) :=
  Rs.okOr ((conversion.parameters.find? (fun (parameter : (Gen.iso19111.model.Parameter α)) => decide (parameter.code = code))).bind (fun (parameter : (Gen.iso19111.model.Parameter α)) => match parameter.value with | Gen.iso19111.model.ParameterValue.Measure measure => some (match measure.unit.kind with | Gen.iso19111.model.UnitKind.Angular => Gen.iso19111.model.Measure.convert_to (α := α) measure (Gen.iso19111.model.UnitOfMeasure.degree (α := α)) | Gen.iso19111.model.UnitKind.Linear => Gen.iso19111.model.Measure.si_value (α := α) measure | _ => measure.value) | _ => none)) (Gen.iso19111.model.FactoryError.Format ("missing conversion parameter " ++ code))

end ProjModel
