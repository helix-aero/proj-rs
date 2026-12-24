-- Written by formal/extract from src/iso19111/bound.rs. Do not edit.
import ProjModel.Text
import ProjModel.Gen.context

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

def Gen.iso19111.bound.GEOID_CORRECTION_FILENAME {α : Type} [Num α] : Int :=
  (8666 : Int)

def Gen.iso19111.bound.GEOID_CORRECTION_FILENAME_NAME {α : Type} [Num α] : String :=
  "Geoid (height correction) model file"

def Gen.iso19111.bound.GRAVITY_RELATED_HEIGHT_METHODS {α : Type} [Num α] : (Array Int) :=
  #[(1025 : Int), (1030 : Int), (1045 : Int), (1047 : Int), (1048 : Int), (1050 : Int),
    (1059 : Int), (1088 : Int), (1060 : Int), (1072 : Int), (1073 : Int), (1081 : Int),
    (1083 : Int), (1089 : Int), (1090 : Int), (1091 : Int), (1092 : Int), (1093 : Int),
    (1094 : Int), (1095 : Int), (1096 : Int), (1097 : Int), (1098 : Int), (1100 : Int),
    (1103 : Int), (1105 : Int), (1109 : Int), (1110 : Int), (1115 : Int), (1118 : Int),
    (1122 : Int), (1124 : Int), (1126 : Int), (1127 : Int), (1128 : Int), (1135 : Int),
    (9661 : Int), (9662 : Int), (9663 : Int), (9664 : Int), (9665 : Int), (9635 : Int)]

def Gen.iso19111.bound.HEIGHT_TO_GEOG3D_METHOD {α : Type} [Num α] : String :=
  "GravityRelatedHeight to Geographic3D"

def Gen.iso19111.bound.HORIZONTAL_SHIFT_GTIFF {α : Type} [Num α] : String :=
  "HORIZONTAL_SHIFT_GTIFF"

inductive Gen.iso19111.bound.Helmert where
  | CoordinateFrame
  | PositionVector
  | Translation
deriving Inhabited, Repr, DecidableEq
def Gen.iso19111.bound.Helmert.toIdx : Gen.iso19111.bound.Helmert → Int
  | .CoordinateFrame => 0
  | .PositionVector => 1
  | .Translation => 2

def Gen.iso19111.bound.METHOD_NADCON {α : Type} [Num α] : Int :=
  (9613 : Int)

def Gen.iso19111.bound.METHOD_NTV2 {α : Type} [Num α] : Int :=
  (9615 : Int)

def Gen.iso19111.bound.NADCON_LATITUDE_FILE_PARAMETER {α : Type} [Num α] : String :=
  "8657"

def Gen.iso19111.bound.NADCON_LONGITUDE_FILE_PARAMETER {α : Type} [Num α] : String :=
  "8658"

def Gen.iso19111.bound.NTV2_FILE_PARAMETER {α : Type} [Num α] : String :=
  "8656"

def Gen.iso19111.bound.bind' {α : Type} [Num α] (source : (Gen.iso19111.model.Crs α)) (hub : (Gen.iso19111.model.Crs α)) (transformation : (Gen.iso19111.model.Transformation α)) : (Gen.iso19111.model.Crs α) :=
  Gen.iso19111.model.Crs.Bound ((Gen.iso19111.model.BoundCRS.create (α := α)) source hub (Gen.iso19111.model.CoordinateOperation.Transformation transformation))

def Gen.iso19111.bound.bound_extent {α : Type} [Num α] (crs : (Gen.iso19111.model.Crs α)) : (Option (Gen.iso19111.model.ObjectDomain α)) := Id.run do
  let domains := Gen.iso19111.model.Crs.domains (α := α) crs
  let t'1 := domains
  let part__2 := t'1
  if ((part__2.size = 2)) then
    let outer := Rs.idx part__2 0
    let inner := Rs.idx part__2 1
    match (Gen.iso19111.model.ObjectDomain.bounding_box (α := α) outer, Gen.iso19111.model.ObjectDomain.bounding_box (α := α) inner) with
    | (.some outer_box, .some inner_box) =>
      if (Gen.iso19111.model.BoundingBox.contains (α := α) outer_box inner_box) = true then
        return some outer
      if (Gen.iso19111.model.BoundingBox.contains (α := α) inner_box outer_box) = true then
        return some inner
    | _ =>
      pure ()
    return none
  else
    match t'1 with
    | _ =>
      pure ()
  return Rs.getO domains 0

def Gen.iso19111.bound.contains_ci {α : Type} [Num α] (text : String) (needle : String) : Bool :=
  Rs.contains (Rs.lower text) (Rs.pStr (Rs.lower needle))

def Gen.iso19111.bound.epsg_method_code {α : Type} [Num α] (transformation : (Gen.iso19111.model.Transformation α)) : Int :=
  (let method := Gen.iso19111.model.Transformation.method' (α := α) transformation; if (Gen.iso19111.model.OperationMethod.code_space' (α := α) method) = "EPSG" then ((Rs.parseInt (-(2 ^ 31)) (2 ^ 31 - 1) (Gen.iso19111.model.OperationMethod.code' (α := α) method)).toOption.getD (0 : Int)) else (0 : Int))

partial def Gen.iso19111.bound.extract_geographic {α : Type} [Num α] (crs : (Gen.iso19111.model.Crs α)) : (Option (Gen.iso19111.model.GeographicCRS α)) :=
  match crs with | Gen.iso19111.model.Crs.Geographic geographic | Gen.iso19111.model.Crs.Geodetic (Gen.iso19111.model.GeodeticCRS.Geographic geographic) => some geographic | Gen.iso19111.model.Crs.Projected projected => (match Gen.iso19111.model.ProjectedCRS.base_crs (α := α) projected with | Gen.iso19111.model.GeodeticCRS.Geographic geographic => some geographic | _ => none) | Gen.iso19111.model.Crs.Bound bound => (Gen.iso19111.bound.extract_geographic (α := α)) (Gen.iso19111.model.BoundCRS.source_crs (α := α) bound) | _ => none

def Gen.iso19111.bound.fix_negative_zero {α : Type} [Num α] (value : α) : α :=
  if Num.eq value (0.0 : α) then (0.0 : α) else value

def Gen.iso19111.bound.has_known_datum {α : Type} [Num α] (crs : (Gen.iso19111.model.Crs α)) : Bool :=
  match crs with | Gen.iso19111.model.Crs.Geodetic (Gen.iso19111.model.GeodeticCRS.Geocentric geocentric) => ((Option.map (fun (datum : (Gen.iso19111.model.GeodeticReferenceFrame α)) => decide ((Gen.iso19111.model.GeodeticReferenceFrame.name (α := α) datum) ≠ "unknown")) (Gen.iso19111.model.GeocentricCRS.datum' (α := α) geocentric)).getD false) || geocentric.ensemble.isSome | _ => (Option.map (fun (datum : (Gen.iso19111.model.GeodeticReferenceFrame α)) => decide ((Gen.iso19111.model.GeodeticReferenceFrame.name (α := α) datum) ≠ "unknown")) (((Gen.iso19111.bound.extract_geographic (α := α)) crs).bind (fun (geographic : (Gen.iso19111.model.GeographicCRS α)) => Gen.iso19111.model.GeographicCRS.datum' (α := α) geographic))).getD false

def Gen.iso19111.bound.helmert_for_towgs84 {α : Type} [Num α] (operation : (Gen.iso19111.model.CoordinateOperation α)) : (Option (Gen.iso19111.model.Transformation α)) := Id.run do
  match operation with
  | Gen.iso19111.model.CoordinateOperation.Transformation transformation =>
    return some transformation
  | Gen.iso19111.model.CoordinateOperation.Concatenated concatenated =>
    let steps := Gen.iso19111.model.ConcatenatedOperation.steps' (α := α) concatenated
    if (Int.ofNat steps.size) ≠ (2 : Int) then
      return none
    let longitude_rotation := match Gen.iso19111.model.ConcatenatedStep.operation' (α := α) (Rs.idx steps (0 : Int)) with | Gen.iso19111.model.CoordinateOperation.Transformation transformation => decide ((Gen.iso19111.model.OperationMethod.code' (α := α) (Gen.iso19111.model.Transformation.method' (α := α) transformation)) = "9601") | Gen.iso19111.model.CoordinateOperation.Conversion conversion => decide ((Gen.iso19111.model.OperationMethod.code' (α := α) (Gen.iso19111.model.Conversion.method' (α := α) conversion)) = "9601") | Gen.iso19111.model.CoordinateOperation.Concatenated _ => false
    if ¬ (longitude_rotation = true) then
      return none
    match Gen.iso19111.model.ConcatenatedStep.operation' (α := α) (Rs.idx steps (1 : Int)) with
    | Gen.iso19111.model.CoordinateOperation.Transformation transformation =>
      return some transformation
    | _ =>
      return none
  | Gen.iso19111.model.CoordinateOperation.Conversion _ =>
    return none

def Gen.iso19111.bound.helmert_kind {α : Type} [Num α] (transformation : (Gen.iso19111.model.Transformation α)) : (Option Gen.iso19111.bound.Helmert) :=
  (let method := Gen.iso19111.model.Transformation.method' (α := α) transformation; let name := Gen.iso19111.model.OperationMethod.name' (α := α) method; let count := Int.ofNat (Gen.iso19111.model.Transformation.parameters' (α := α) transformation).size; let code := (Gen.iso19111.bound.epsg_method_code (α := α)) transformation; if ((count = (7 : Int)) ∧ (((Gen.iso19111.bound.contains_ci (α := α)) name "Coordinate Frame") = true)) ∨ ((decide ((code = (1032 : Int)) ∨ (code = (1132 : Int)) ∨ (code = (9607 : Int)) ∨ (code = (1133 : Int)) ∨ (code = (1140 : Int)) ∨ (code = (1038 : Int)) ∨ (code = (1149 : Int)))) = true) then (some Gen.iso19111.bound.Helmert.CoordinateFrame) else (if ((count = (7 : Int)) ∧ (((Gen.iso19111.bound.contains_ci (α := α)) name "Position Vector") = true)) ∨ ((decide ((code = (1033 : Int)) ∨ (code = (9606 : Int)) ∨ (code = (1037 : Int)))) = true) then (some Gen.iso19111.bound.Helmert.PositionVector) else (if ((count = (3 : Int)) ∧ (((Gen.iso19111.bound.contains_ci (α := α)) name "Geocentric translations") = true)) ∨ ((decide ((code = (1031 : Int)) ∨ (code = (9603 : Int)) ∨ (code = (1035 : Int)))) = true) then (some Gen.iso19111.bound.Helmert.Translation) else none)))

def Gen.iso19111.bound.hub_is_wgs84 {α : Type} [Num α] (hub : (Gen.iso19111.model.Crs α)) : Bool :=
  (match hub with | Gen.iso19111.model.Crs.Geographic _ | Gen.iso19111.model.Crs.Geodetic _ => true | _ => false) && (Rs.eqIgnoreCase (Gen.iso19111.model.Crs.name (α := α) hub) "WGS 84")

def Gen.iso19111.bound.starts_with_ci {α : Type} [Num α] (text : String) (prefix' : String) : Bool :=
  (Option.map (fun (head : String) => Rs.eqIgnoreCase head prefix') (Rs.getStr text 0 (Rs.slen prefix'))).getD false

def Gen.iso19111.bound.is_gravity_related_height {α : Type} [Num α] (transformation : (Gen.iso19111.model.Transformation α)) : Bool := Id.run do
  let method := Gen.iso19111.model.Transformation.method' (α := α) transformation
  if ((Gen.iso19111.bound.starts_with_ci (α := α)) (Gen.iso19111.model.OperationMethod.name' (α := α) method) "Geographic3D to GravityRelatedHeight") = true then
    return true
  return (decide ((Gen.iso19111.model.OperationMethod.code_space' (α := α) method) = "EPSG")) && ((Option.map (fun (code : Int) => (Gen.iso19111.bound.GRAVITY_RELATED_HEIGHT_METHODS (α := α) : (Array Int)).contains code) (Rs.parseInt (-(2 ^ 31)) (2 ^ 31 - 1) (Gen.iso19111.model.OperationMethod.code' (α := α) method)).toOption).getD false)

def Gen.iso19111.bound.several_unrelated_domains {α : Type} [Num α] (crs : (Gen.iso19111.model.Crs α)) : Bool := Id.run do
  let domains := Gen.iso19111.model.Crs.domains (α := α) crs
  if (Int.ofNat domains.size) = (2 : Int) then
    match (Gen.iso19111.model.ObjectDomain.bounding_box (α := α) (Rs.idx domains (0 : Int)), Gen.iso19111.model.ObjectDomain.bounding_box (α := α) (Rs.idx domains (1 : Int))) with
    | (.some outer, .some inner) =>
      if ((Gen.iso19111.model.BoundingBox.contains (α := α) outer inner) = true) ∨ ((Gen.iso19111.model.BoundingBox.contains (α := α) inner outer) = true) then
        return false
    | _ =>
      pure ()
  return decide ((Int.ofNat domains.size) > (1 : Int))

end ProjModel
