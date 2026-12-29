-- Written by formal/extract from src/iso19111/bound.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.iso19111.bound.s00
import ProjModel.Gen.iso19111.model.s00
import ProjModel.Gen.iso19111.model.s01

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.iso19111.bound.epsg_method_code {α : Type} [Num α] (transformation : (Gen.iso19111.model.Transformation α)) : Int :=
  (let method := Gen.iso19111.model.Transformation.method' (α := α) transformation; if (Gen.iso19111.model.OperationMethod.code_space' (α := α) method) = "EPSG" then ((Rs.parseInt (-(2 ^ 31)) (2 ^ 31 - 1) (Gen.iso19111.model.OperationMethod.code' (α := α) method)).toOption.getD (0 : Int)) else (0 : Int))

@[nospecialize] def Gen.iso19111.bound.helmert_kind {α : Type} [Num α] (transformation : (Gen.iso19111.model.Transformation α)) : (Option Gen.iso19111.bound.Helmert) :=
  (let method := Gen.iso19111.model.Transformation.method' (α := α) transformation; let name := Gen.iso19111.model.OperationMethod.name' (α := α) method; let count := Int.ofNat (Gen.iso19111.model.Transformation.parameters' (α := α) transformation).size; let code := (Gen.iso19111.bound.epsg_method_code (α := α)) transformation; if ((count = (7 : Int)) ∧ (((Gen.iso19111.bound.contains_ci (α := α)) name "Coordinate Frame") = true)) ∨ ((decide ((code = (1032 : Int)) ∨ (code = (1132 : Int)) ∨ (code = (9607 : Int)) ∨ (code = (1133 : Int)) ∨ (code = (1140 : Int)) ∨ (code = (1038 : Int)) ∨ (code = (1149 : Int)))) = true) then (some Gen.iso19111.bound.Helmert.CoordinateFrame) else (if ((count = (7 : Int)) ∧ (((Gen.iso19111.bound.contains_ci (α := α)) name "Position Vector") = true)) ∨ ((decide ((code = (1033 : Int)) ∨ (code = (9606 : Int)) ∨ (code = (1037 : Int)))) = true) then (some Gen.iso19111.bound.Helmert.PositionVector) else (if ((count = (3 : Int)) ∧ (((Gen.iso19111.bound.contains_ci (α := α)) name "Geocentric translations") = true)) ∨ ((decide ((code = (1031 : Int)) ∨ (code = (9603 : Int)) ∨ (code = (1035 : Int)))) = true) then (some Gen.iso19111.bound.Helmert.Translation) else none)))

@[nospecialize] def Gen.iso19111.bound.towgs84_slot {α : Type} [Num α] (parameter : (Gen.iso19111.model.Parameter α)) : (Option Int) :=
  match Gen.iso19111.model.Parameter.epsg_code (α := α) parameter with | 8605 => some (0 : Int) | 8606 => some (1 : Int) | 8607 => some (2 : Int) | 8608 => some (3 : Int) | 8609 => some (4 : Int) | 8610 => some (5 : Int) | 8611 => some (6 : Int) | _ => none

@[nospecialize] def Gen.iso19111.bound.geoid_file_parameter {α : Type} [Num α] (transformation : (Gen.iso19111.model.Transformation α)) : (Option String) :=
  (Gen.iso19111.model.Transformation.parameters' (α := α) transformation).findSome? (fun (parameter : (Gen.iso19111.model.Parameter α)) => (let is_file := (decide ((Gen.iso19111.model.Parameter.epsg_code (α := α) parameter) = (Gen.iso19111.bound.GEOID_CORRECTION_FILENAME (α := α) : Int))) || (decide ((Gen.iso19111.model.Parameter.name' (α := α) parameter) = (Gen.iso19111.bound.GEOID_CORRECTION_FILENAME_NAME (α := α) : String))); (let t'1 := Gen.iso19111.model.Parameter.value' (α := α) parameter; match t'1 with | Gen.iso19111.model.ParameterValue.Filename name => (if (is_file = true) then (some name) else (match t'1 with | _ => none)) | _ => (match t'1 with | _ => none))))

@[nospecialize] def Gen.iso19111.bound.is_gravity_related_height {α : Type} [Num α] (transformation : (Gen.iso19111.model.Transformation α)) : Bool := Id.run do
  let method := Gen.iso19111.model.Transformation.method' (α := α) transformation
  if ((Gen.iso19111.bound.starts_with_ci (α := α)) (Gen.iso19111.model.OperationMethod.name' (α := α) method) "Geographic3D to GravityRelatedHeight") = true then
    return true
  return (decide ((Gen.iso19111.model.OperationMethod.code_space' (α := α) method) = "EPSG")) && ((Option.map (fun (code : Int) => (Gen.iso19111.bound.GRAVITY_RELATED_HEIGHT_METHODS (α := α) : (Array Int)).contains code) (Rs.parseInt (-(2 ^ 31)) (2 ^ 31 - 1) (Gen.iso19111.model.OperationMethod.code' (α := α) method)).toOption).getD false)

@[nospecialize] def Gen.iso19111.bound.extract_geographic.once {α : Type} [Num α] (rec' : ∀ (crs : (Gen.iso19111.model.Crs α)), (Option (Gen.iso19111.model.GeographicCRS α))) (crs : (Gen.iso19111.model.Crs α)) : (Option (Gen.iso19111.model.GeographicCRS α)) :=
  match crs with | Gen.iso19111.model.Crs.Geographic geographic | Gen.iso19111.model.Crs.Geodetic (Gen.iso19111.model.GeodeticCRS.Geographic geographic) => some geographic | Gen.iso19111.model.Crs.Projected projected => (match Gen.iso19111.model.ProjectedCRS.base_crs (α := α) projected with | Gen.iso19111.model.GeodeticCRS.Geographic geographic => some geographic | _ => none) | Gen.iso19111.model.Crs.Bound bound => (rec') (Gen.iso19111.model.BoundCRS.source_crs (α := α) bound) | _ => none

@[nospecialize] def Gen.iso19111.bound.extract_geographic.deep {α : Type} [Num α] (n : Nat) : ∀ (crs : (Gen.iso19111.model.Crs α)), (Option (Gen.iso19111.model.GeographicCRS α)) :=
  match n with
  | 0 => fun crs => default
  | n + 1 => fun crs => Gen.iso19111.bound.extract_geographic.once (α := α) (Gen.iso19111.bound.extract_geographic.deep (α := α) n) crs

@[nospecialize] def Gen.iso19111.bound.extract_geographic {α : Type} [Num α] (crs : (Gen.iso19111.model.Crs α)) : (Option (Gen.iso19111.model.GeographicCRS α)) :=
  Gen.iso19111.bound.extract_geographic.once (α := α) (Gen.iso19111.bound.extract_geographic.deep (α := α) Rs.loopFuel) crs

@[nospecialize] def Gen.iso19111.bound.bound_extent {α : Type} [Num α] (crs : (Gen.iso19111.model.Crs α)) : (Option (Gen.iso19111.model.ObjectDomain α)) := Id.run do
  let domains := Gen.iso19111.model.Crs.domains (α := α) crs
  let t'1 := domains
  let part__2 := t'1
  if ((part__2.size = 2)) then
    let outer := Rs.idx part__2 0
    let inner := Rs.idx part__2 1
    match (Gen.iso19111.model.ObjectDomain.bounding_box (α := α) outer, Gen.iso19111.model.ObjectDomain.bounding_box (α := α) inner) with
    | (some outer_box, some inner_box) =>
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

@[nospecialize] def Gen.iso19111.bound.has_known_datum {α : Type} [Num α] (crs : (Gen.iso19111.model.Crs α)) : Bool :=
  match crs with | Gen.iso19111.model.Crs.Geodetic (Gen.iso19111.model.GeodeticCRS.Geocentric geocentric) => ((Option.map (fun (datum : (Gen.iso19111.model.GeodeticReferenceFrame α)) => decide ((Gen.iso19111.model.GeodeticReferenceFrame.name (α := α) datum) ≠ "unknown")) (Gen.iso19111.model.GeocentricCRS.datum' (α := α) geocentric)).getD false) || geocentric.ensemble.isSome | _ => (Option.map (fun (datum : (Gen.iso19111.model.GeodeticReferenceFrame α)) => decide ((Gen.iso19111.model.GeodeticReferenceFrame.name (α := α) datum) ≠ "unknown")) (((Gen.iso19111.bound.extract_geographic (α := α)) crs).bind (fun (geographic : (Gen.iso19111.model.GeographicCRS α)) => Gen.iso19111.model.GeographicCRS.datum' (α := α) geographic))).getD false

@[nospecialize] def Gen.iso19111.bound.helmert_for_towgs84 {α : Type} [Num α] (operation : (Gen.iso19111.model.CoordinateOperation α)) : (Option (Gen.iso19111.model.Transformation α)) := Id.run do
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

@[nospecialize] def Gen.iso19111.bound.several_unrelated_domains {α : Type} [Num α] (crs : (Gen.iso19111.model.Crs α)) : Bool := Id.run do
  let domains := Gen.iso19111.model.Crs.domains (α := α) crs
  if (Int.ofNat domains.size) = (2 : Int) then
    match (Gen.iso19111.model.ObjectDomain.bounding_box (α := α) (Rs.idx domains (0 : Int)), Gen.iso19111.model.ObjectDomain.bounding_box (α := α) (Rs.idx domains (1 : Int))) with
    | (some outer, some inner) =>
      if ((Gen.iso19111.model.BoundingBox.contains (α := α) outer inner) = true) ∨ ((Gen.iso19111.model.BoundingBox.contains (α := α) inner outer) = true) then
        return false
    | _ =>
      pure ()
  return decide ((Int.ofNat domains.size) > (1 : Int))

end ProjModel
