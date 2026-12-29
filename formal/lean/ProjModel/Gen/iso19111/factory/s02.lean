-- Written by formal/extract from src/iso19111/factory.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.iso19111.compound.s00
import ProjModel.Gen.iso19111.equiv.s00
import ProjModel.Gen.iso19111.factory.s00
import ProjModel.Gen.iso19111.factory.s01
import ProjModel.Gen.iso19111.json.s00
import ProjModel.Gen.iso19111.model.s00
import ProjModel.Gen.iso19111.model.s01
import ProjModel.Gen.iso19111.parammap.s01
import ProjModel.Gen.iso19111.select.s00
import ProjModel.Gen.iso19111.wkt_import.s00
import ProjModel.Gen.outside.s00

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

inductive Gen.iso19111.factory.DatumOrEnsemble (α : Type) where
  | Datum (f0 : (Gen.iso19111.model.GeodeticReferenceFrame α))
  | Ensemble (f0 : (Gen.iso19111.model.DatumEnsemble α))
deriving Inhabited

inductive Gen.iso19111.factory.VerticalOrEnsemble (α : Type) where
  | Datum (f0 : (Gen.iso19111.model.VerticalReferenceFrame α))
  | Ensemble (f0 : (Gen.iso19111.model.DatumEnsemble α))
deriving Inhabited

@[nospecialize] def Gen.iso19111.factory.geographic_of {α : Type} [Num α] (crs : (Gen.iso19111.model.Crs α)) : (Option (Gen.iso19111.model.GeographicCRS α)) :=
  match crs with | Gen.iso19111.model.Crs.Geographic crs'1 | Gen.iso19111.model.Crs.Geodetic (Gen.iso19111.model.GeodeticCRS.Geographic crs'1) => some crs'1 | _ => none

@[nospecialize] def Gen.iso19111.factory.is_geocentric_crs {α : Type} [Num α] (crs : (Gen.iso19111.model.Crs α)) : Bool :=
  match crs with | Gen.iso19111.model.Crs.Geodetic (Gen.iso19111.model.GeodeticCRS.Geocentric _) => true | _ => false

@[nospecialize] def Gen.iso19111.factory.crs_qualifier {α : Type} [Num α] (crs : (Gen.iso19111.model.Crs α)) : String :=
  if ((Gen.iso19111.factory.is_geocentric_crs (α := α)) crs) = true then " (geocentric)" else (match (Gen.iso19111.factory.geographic_of (α := α)) crs with | some geographic => (if (Int.ofNat (Gen.iso19111.model.EllipsoidalCS.axes' (α := α) (Gen.iso19111.model.GeographicCRS.coordinate_system' (α := α) geographic)).size) = (2 : Int) then " (geog2D)" else " (geog3D)") | _ => "")

@[nospecialize] def Gen.iso19111.factory.depth_crs_from_height {α : Type} [Num α] (vertical : (Gen.iso19111.model.VerticalCRS α)) : (Gen.iso19111.model.Crs α) :=
  (let stem := (Rs.stripSuffix (Gen.iso19111.model.VerticalCRS.name (α := α) vertical) (Rs.pStr " height")).getD (Gen.iso19111.model.VerticalCRS.name (α := α) vertical); let unit := Gen.iso19111.model.Axis.unit' (α := α) (Gen.iso19111.model.VerticalCS.axis' (α := α) (Gen.iso19111.model.VerticalCRS.coordinate_system' (α := α) vertical)); Gen.iso19111.model.Crs.Vertical ({ identified := (Gen.iso19111.model.Identified.named (α := α)) (stem ++ " depth"), datum := Gen.iso19111.model.VerticalCRS.datum' (α := α) vertical, ensemble := Gen.iso19111.model.VerticalCRS.datum_ensemble (α := α) vertical, coordinate_system := ({ identified := (Gen.iso19111.model.Identified.named (α := α)) "", axis := (Gen.iso19111.model.Axis.new (α := α)) "Gravity-related depth" "D" "down" unit } : (Gen.iso19111.model.VerticalCS α)), geoid_models := #[] } : (Gen.iso19111.model.VerticalCRS α)))

@[nospecialize] def Gen.iso19111.factory.step_endpoints {α : Type} [Num α] (step : (Gen.iso19111.model.ConcatenatedStep α)) : ((Option (Gen.iso19111.model.Crs α)) × (Option (Gen.iso19111.model.Crs α))) :=
  match Gen.iso19111.model.ConcatenatedStep.operation' (α := α) step with | Gen.iso19111.model.CoordinateOperation.Transformation operation => (Gen.iso19111.model.Transformation.source_crs (α := α) operation, Gen.iso19111.model.Transformation.target_crs (α := α) operation) | Gen.iso19111.model.CoordinateOperation.Conversion operation => (Gen.iso19111.model.Conversion.source_crs (α := α) operation, Gen.iso19111.model.Conversion.target_crs (α := α) operation) | Gen.iso19111.model.CoordinateOperation.Concatenated operation => (Gen.iso19111.model.ConcatenatedOperation.source_crs (α := α) operation, Gen.iso19111.model.ConcatenatedOperation.target_crs (α := α) operation)

@[nospecialize] def Gen.iso19111.factory.effective_endpoints {α : Type} [Num α] (step : (Gen.iso19111.model.ConcatenatedStep α)) : ((Option (Gen.iso19111.model.Crs α)) × (Option (Gen.iso19111.model.Crs α))) :=
  (let (source, target) := (Gen.iso19111.factory.step_endpoints (α := α)) step; if step.reverse = true then (target, source) else (source, target))

@[nospecialize] def Gen.iso19111.factory.set_conversion_endpoints {α : Type} [Num α] (step : (Gen.iso19111.model.ConcatenatedStep α)) (source : (Gen.iso19111.model.Crs α)) (target : (Gen.iso19111.model.Crs α)) : (Gen.iso19111.model.ConcatenatedStep α) := Id.run do
  let mut step := step
  match step.operation with
  | Gen.iso19111.model.CoordinateOperation.Conversion conversion =>
    let mut conversion := conversion
    conversion := ({ conversion with source := some source } : (Gen.iso19111.model.Conversion α))
    step := ({ step with operation := Gen.iso19111.model.CoordinateOperation.Conversion conversion } : (Gen.iso19111.model.ConcatenatedStep α))
    conversion := ({ conversion with target := some target } : (Gen.iso19111.model.Conversion α))
    step := ({ step with operation := Gen.iso19111.model.CoordinateOperation.Conversion conversion } : (Gen.iso19111.model.ConcatenatedStep α))
  | _ =>
    pure ()
  return step

@[nospecialize] def Gen.iso19111.factory.set_effective_endpoints {α : Type} [Num α] (step : (Gen.iso19111.model.ConcatenatedStep α)) (source : (Gen.iso19111.model.Crs α)) (target : (Gen.iso19111.model.Crs α)) : (Gen.iso19111.model.ConcatenatedStep α) := Id.run do
  let mut step := step
  if step.reverse = true then
    let t'2 := Gen.iso19111.factory.set_conversion_endpoints (α := α) step target source
    step := t'2
  else
    let t'4 := Gen.iso19111.factory.set_conversion_endpoints (α := α) step source target
    step := t'4
  return step

@[nospecialize] def Gen.iso19111.factory.assign_missing_conversion_crs {α : Type} [Num α] (steps : (Array (Gen.iso19111.model.ConcatenatedStep α))) (concatenated_source : (Gen.iso19111.model.Crs α)) (concatenated_target : (Gen.iso19111.model.Crs α)) : (Array (Gen.iso19111.model.ConcatenatedStep α)) := Id.run do
  let mut steps := steps
  let len := Int.ofNat steps.size
  if len ≥ (2 : Int) then
    let first_is_bare_conversion := match Gen.iso19111.model.ConcatenatedStep.operation' (α := α) (Rs.idx steps (0 : Int)) with | Gen.iso19111.model.CoordinateOperation.Conversion conversion => (if (((Gen.iso19111.model.Conversion.source_crs (α := α) conversion).isNone = true) ∧ ((Gen.iso19111.model.Conversion.target_crs (α := α) conversion).isNone = true)) then true else (match Gen.iso19111.model.ConcatenatedStep.operation' (α := α) (Rs.idx steps (0 : Int)) with | _ => false)) | _ => (match Gen.iso19111.model.ConcatenatedStep.operation' (α := α) (Rs.idx steps (0 : Int)) with | _ => false)
    if first_is_bare_conversion = true then
      match ((Gen.iso19111.factory.effective_endpoints (α := α)) (Rs.idx steps (1 : Int))).1 with
      | some next =>
        let t'2 := Gen.iso19111.factory.set_effective_endpoints (α := α) (Rs.idx steps (0 : Int)) concatenated_source next
        steps := Rs.setIdx steps (0 : Int) t'2
      | _ =>
        pure ()
  for index in Rs.rangeI (1 : Int) len do
    let mut t'3 : String := default
    let t'4 := Gen.iso19111.model.ConcatenatedStep.operation' (α := α) (Rs.idx steps index)
    match t'4 with
    | Gen.iso19111.model.CoordinateOperation.Conversion conversion =>
      let t'7 := index
      if (((Gen.iso19111.model.Conversion.source_crs (α := α) conversion).isNone = true) ∧ ((Gen.iso19111.model.Conversion.target_crs (α := α) conversion).isNone = true)) then
        t'3 := Gen.iso19111.model.OperationMethod.code' (α := α) (Gen.iso19111.model.Conversion.method' (α := α) conversion)
      else
        match t'4 with
        | _ =>
          let t'10 := index
          continue
    | _ =>
      match t'4 with
      | _ =>
        let t'13 := index
        continue
    let method := t'3
    let previous := ((Gen.iso19111.factory.effective_endpoints (α := α)) (Rs.idx steps (index - (1 : Int)))).2
    let next := (if (decide ((index + (1 : Int)) < len)) then some ((Gen.iso19111.factory.effective_endpoints (α := α)) (Rs.idx steps (index + (1 : Int)))).1 else none).join
    if (index + (1 : Int)) < len then
      match (previous, next) with
      | (some source, some target) =>
        let t'15 := Gen.iso19111.factory.set_effective_endpoints (α := α) (Rs.idx steps index) source target
        steps := Rs.setIdx steps index t'15
        continue
      | _ =>
        pure ()
      if method = "1068" then
        match previous with
        | some (Gen.iso19111.model.Crs.Vertical vertical) =>
          if ((Rs.endsWith (Gen.iso19111.model.VerticalCRS.name (α := α) vertical) (Rs.pStr " height")) = true) ∧ ((Gen.iso19111.model.Axis.direction' (α := α) (Gen.iso19111.model.VerticalCS.axis' (α := α) (Gen.iso19111.model.VerticalCRS.coordinate_system' (α := α) vertical))) = "up") then
            let depth := (Gen.iso19111.factory.depth_crs_from_height (α := α)) vertical
            match previous with
            | some source =>
              let t'19 := Gen.iso19111.factory.set_effective_endpoints (α := α) (Rs.idx steps index) source depth
              steps := Rs.setIdx steps index t'19
            | _ =>
              pure ()
        | _ =>
          pure ()
    else
      match previous with
      | some source =>
        let t'24 := Gen.iso19111.factory.set_effective_endpoints (α := α) (Rs.idx steps index) source concatenated_target
        steps := Rs.setIdx steps index t'24
      | _ =>
        pure ()
  return steps

@[nospecialize] def Gen.iso19111.factory.owned_endpoints {α : Type} [Num α] (step : (Gen.iso19111.model.ConcatenatedStep α)) : (Option ((Gen.iso19111.model.Crs α) × (Gen.iso19111.model.Crs α))) := do
  let (source, target) := (Gen.iso19111.factory.step_endpoints (α := α)) step
  let t'1 ← source
  let t'2 ← target
  some (t'1, t'2)

@[nospecialize] def Gen.iso19111.factory.steps_accuracy {α : Type} [Num α] (steps : (Array (Gen.iso19111.model.ConcatenatedStep α))) : (Option α) :=
  Option.map (Gen.iso19111.compound.stored_accuracy (α := α)) (Option.map (fun x => Rs.sumF x) (Rs.sequenceO (steps.map (fun (step : (Gen.iso19111.model.ConcatenatedStep α)) => match (step.operation, Gen.iso19111.model.CoordinateOperation.accuracy (α := α) step.operation) with | (_, some accuracy) => some accuracy | (Gen.iso19111.model.CoordinateOperation.Conversion _, none) => some (0.0 : α) | _ => none))))

@[nospecialize] def Gen.iso19111.factory.with_endpoints_of {α : Type} [Num α] (operation : (Gen.iso19111.model.CoordinateOperation α)) (source : (Gen.iso19111.model.Crs α)) (target : (Gen.iso19111.model.Crs α)) : (Gen.iso19111.model.CoordinateOperation α) := Id.run do
  let mut operation := operation
  let (source'1, target'2) := (Gen.iso19111.model.Crs.share (α := α) source, Gen.iso19111.model.Crs.share (α := α) target)
  match operation with
  | Gen.iso19111.model.CoordinateOperation.Conversion conversion =>
    let mut conversion := conversion
    conversion := ({ conversion with source := some source'1 } : (Gen.iso19111.model.Conversion α))
    operation := Gen.iso19111.model.CoordinateOperation.Conversion conversion
    conversion := ({ conversion with target := some target'2 } : (Gen.iso19111.model.Conversion α))
    operation := Gen.iso19111.model.CoordinateOperation.Conversion conversion
  | Gen.iso19111.model.CoordinateOperation.Transformation transformation =>
    let mut transformation := transformation
    transformation := ({ transformation with source := some source'1 } : (Gen.iso19111.model.Transformation α))
    operation := Gen.iso19111.model.CoordinateOperation.Transformation transformation
    transformation := ({ transformation with target := some target'2 } : (Gen.iso19111.model.Transformation α))
    operation := Gen.iso19111.model.CoordinateOperation.Transformation transformation
  | Gen.iso19111.model.CoordinateOperation.Concatenated concatenated =>
    let mut concatenated := concatenated
    concatenated := ({ concatenated with source := some source'1 } : (Gen.iso19111.model.ConcatenatedOperation α))
    operation := Gen.iso19111.model.CoordinateOperation.Concatenated concatenated
    concatenated := ({ concatenated with target := some target'2 } : (Gen.iso19111.model.ConcatenatedOperation α))
    operation := Gen.iso19111.model.CoordinateOperation.Concatenated concatenated
  return operation

@[nospecialize] def Gen.iso19111.factory.as_geodetic {α : Type} [Num α] (crs : (Gen.iso19111.model.Crs α)) : (Option (Gen.iso19111.model.GeodeticCRS α)) :=
  match crs with | Gen.iso19111.model.Crs.Geographic geographic => some (Gen.iso19111.model.GeodeticCRS.Geographic geographic) | Gen.iso19111.model.Crs.Geodetic geodetic => some geodetic | _ => none

@[nospecialize] def Gen.iso19111.factory.with_identified {α : Type} [Num α] (crs : (Gen.iso19111.model.GeodeticCRS α)) (identified : (Gen.iso19111.model.Identified α)) : (Gen.iso19111.model.GeodeticCRS α) :=
  match crs with | Gen.iso19111.model.GeodeticCRS.Geographic crs'1 => Gen.iso19111.model.GeodeticCRS.Geographic ({ crs'1 with identified := identified } : (Gen.iso19111.model.GeographicCRS α)) | Gen.iso19111.model.GeodeticCRS.Geocentric crs'2 => Gen.iso19111.model.GeodeticCRS.Geocentric ({ crs'2 with identified := identified } : (Gen.iso19111.model.GeocentricCRS α)) | Gen.iso19111.model.GeodeticCRS.Spherical crs'3 => Gen.iso19111.model.GeodeticCRS.Spherical ({ crs'3 with identified := identified } : (Gen.iso19111.model.SphericalGeodeticCRS α))

inductive Gen.iso19111.factory.AuthorityObject (α : Type) where
  | Extent (f0 : (Gen.iso19111.model.ObjectDomain α))
  | Unit (f0 : (Gen.iso19111.model.UnitOfMeasure α))
  | PrimeMeridian (f0 : (Gen.iso19111.model.PrimeMeridian α))
  | Ellipsoid (f0 : (Gen.iso19111.model.Ellipsoid α))
  | Datum (f0 : (Gen.iso19111.model.Datum α))
  | DatumEnsemble (f0 : (Gen.iso19111.model.DatumEnsemble α))
  | Crs (f0 : (Gen.iso19111.model.Crs α))
  | Operation (f0 : (Gen.iso19111.model.CoordinateOperation α))
deriving Inhabited

@[nospecialize] def Gen.iso19111.factory.geodetic_class {α : Type} [Num α] (crs : (Gen.iso19111.model.GeodeticCRS α)) : Int :=
  match crs with | Gen.iso19111.model.GeodeticCRS.Geographic _ => (10 : Int) | Gen.iso19111.model.GeodeticCRS.Geocentric _ => (11 : Int) | Gen.iso19111.model.GeodeticCRS.Spherical _ => (12 : Int)

@[nospecialize] def Gen.iso19111.factory.AuthorityObject.class' {α : Type} [Num α] (self : (Gen.iso19111.factory.AuthorityObject α)) : Int :=
  match self with | Gen.iso19111.factory.AuthorityObject.Ellipsoid _ => (1 : Int) | Gen.iso19111.factory.AuthorityObject.Datum (Gen.iso19111.model.Datum.Geodetic _) => (2 : Int) | Gen.iso19111.factory.AuthorityObject.Datum (Gen.iso19111.model.Datum.Vertical _) => (3 : Int) | Gen.iso19111.factory.AuthorityObject.Datum (Gen.iso19111.model.Datum.Engineering _) => (4 : Int) | Gen.iso19111.factory.AuthorityObject.DatumEnsemble _ => (5 : Int) | Gen.iso19111.factory.AuthorityObject.PrimeMeridian _ => (6 : Int) | Gen.iso19111.factory.AuthorityObject.Crs (Gen.iso19111.model.Crs.Geographic _) => (10 : Int) | Gen.iso19111.factory.AuthorityObject.Crs (Gen.iso19111.model.Crs.Geodetic crs) => (Gen.iso19111.factory.geodetic_class (α := α)) crs | Gen.iso19111.factory.AuthorityObject.Crs (Gen.iso19111.model.Crs.Projected _) => (13 : Int) | Gen.iso19111.factory.AuthorityObject.Crs (Gen.iso19111.model.Crs.Vertical _) => (14 : Int) | Gen.iso19111.factory.AuthorityObject.Crs (Gen.iso19111.model.Crs.Compound _) => (15 : Int) | Gen.iso19111.factory.AuthorityObject.Crs (Gen.iso19111.model.Crs.Bound _) => (16 : Int) | Gen.iso19111.factory.AuthorityObject.Crs (Gen.iso19111.model.Crs.Engineering _) => (17 : Int) | Gen.iso19111.factory.AuthorityObject.Crs (Gen.iso19111.model.Crs.DerivedProjected _) => (18 : Int) | Gen.iso19111.factory.AuthorityObject.Crs (Gen.iso19111.model.Crs.Temporal _) => (19 : Int) | Gen.iso19111.factory.AuthorityObject.Crs (Gen.iso19111.model.Crs.Parametric _) => (23 : Int) | Gen.iso19111.factory.AuthorityObject.Crs (Gen.iso19111.model.Crs.Derived _) => (24 : Int) | Gen.iso19111.factory.AuthorityObject.Operation (Gen.iso19111.model.CoordinateOperation.Conversion _) => (20 : Int) | Gen.iso19111.factory.AuthorityObject.Operation (Gen.iso19111.model.CoordinateOperation.Transformation _) => (21 : Int) | Gen.iso19111.factory.AuthorityObject.Operation (Gen.iso19111.model.CoordinateOperation.Concatenated _) => (22 : Int) | Gen.iso19111.factory.AuthorityObject.Extent _ => (30 : Int) | Gen.iso19111.factory.AuthorityObject.Unit _ => (31 : Int)

@[nospecialize] def Gen.iso19111.factory.AuthorityObject.identifiers {α : Type} [Num α] (self : (Gen.iso19111.factory.AuthorityObject α)) : (Array Gen.iso19111.model.Identifier) :=
  match self with | Gen.iso19111.factory.AuthorityObject.Ellipsoid object => Gen.iso19111.model.Ellipsoid.identifiers (α := α) object | Gen.iso19111.factory.AuthorityObject.Datum (Gen.iso19111.model.Datum.Geodetic object) => Gen.iso19111.model.GeodeticReferenceFrame.identifiers (α := α) object | Gen.iso19111.factory.AuthorityObject.Datum (Gen.iso19111.model.Datum.Vertical object) => Gen.iso19111.model.VerticalReferenceFrame.identifiers (α := α) object | Gen.iso19111.factory.AuthorityObject.Datum (Gen.iso19111.model.Datum.Engineering object) => Gen.iso19111.model.EngineeringDatum.identifiers (α := α) object | Gen.iso19111.factory.AuthorityObject.DatumEnsemble object => Gen.iso19111.model.DatumEnsemble.identifiers (α := α) object | Gen.iso19111.factory.AuthorityObject.Crs object => Gen.iso19111.model.Crs.identifiers (α := α) object | Gen.iso19111.factory.AuthorityObject.PrimeMeridian object => Gen.iso19111.model.PrimeMeridian.identifiers (α := α) object | Gen.iso19111.factory.AuthorityObject.Operation object => Gen.iso19111.model.CoordinateOperation.identifiers (α := α) object | Gen.iso19111.factory.AuthorityObject.Extent _ | Gen.iso19111.factory.AuthorityObject.Unit _ => #[]

structure Gen.iso19111.factory.BuiltObject (α : Type) where
  matched_name : String
  object : (Gen.iso19111.factory.AuthorityObject α)
deriving Inhabited

@[nospecialize] def Gen.iso19111.factory.operation_extent.once {α : Type} [Num α] (rec' : ∀ (operation : (Gen.iso19111.model.CoordinateOperation α)), (Option (Gen.iso19111.model.ObjectDomain α))) (operation : (Gen.iso19111.model.CoordinateOperation α)) : (Option (Gen.iso19111.model.ObjectDomain α)) := do
  let geographic_geocentric := match operation with | Gen.iso19111.model.CoordinateOperation.Transformation transformation => (if ((Gen.iso19111.model.OperationMethod.code' (α := α) (Gen.iso19111.model.Transformation.method' (α := α) transformation)) = "9602") then true else (match operation with | _ => false)) | _ => (match operation with | _ => false)
  if ((match operation with | Gen.iso19111.model.CoordinateOperation.Conversion _ => true | _ => false) = true) ∨ (geographic_geocentric = true) then
    return (← some (Gen.iso19111.factory.world_extent (α := α)))
  match Rs.getO (Gen.iso19111.model.CoordinateOperation.domains (α := α) operation) 0 with
  | some domain =>
    return (← some ((Gen.iso19111.factory.extent_of (α := α)) domain))
  | _ =>
    pure ()
  let Gen.iso19111.model.CoordinateOperation.Concatenated concatenated := operation
    | return (← none)
  let mut extent : (Option (Gen.iso19111.model.ObjectDomain α)) := none
  for step in concatenated.steps do
    let some part := (rec') step.operation
      | continue
    let mut t'4 : (Gen.iso19111.model.ObjectDomain α) := default
    match extent with
    | none =>
      t'4 := part
    | some sofar =>
      let t'7 ← (Gen.iso19111.factory.intersect_extents (α := α)) sofar part
      t'4 := t'7
    extent := some t'4
  extent

@[nospecialize] def Gen.iso19111.factory.operation_extent.deep {α : Type} [Num α] (n : Nat) : ∀ (operation : (Gen.iso19111.model.CoordinateOperation α)), (Option (Gen.iso19111.model.ObjectDomain α)) :=
  match n with
  | 0 => fun operation => default
  | n + 1 => fun operation => Gen.iso19111.factory.operation_extent.once (α := α) (Gen.iso19111.factory.operation_extent.deep (α := α) n) operation

@[nospecialize] def Gen.iso19111.factory.operation_extent {α : Type} [Num α] (operation : (Gen.iso19111.model.CoordinateOperation α)) : (Option (Gen.iso19111.model.ObjectDomain α)) :=
  Gen.iso19111.factory.operation_extent.once (α := α) (Gen.iso19111.factory.operation_extent.deep (α := α) Rs.loopFuel) operation

@[nospecialize] def Gen.iso19111.factory.crs_extent.once {α : Type} [Num α] (rec' : ∀ (crs : (Gen.iso19111.model.Crs α)), (Option (Gen.iso19111.model.ObjectDomain α))) (crs : (Gen.iso19111.model.Crs α)) : (Option (Gen.iso19111.model.ObjectDomain α)) := do
  match crs with
  | Gen.iso19111.model.Crs.Compound compound =>
    match Rs.getO (Gen.iso19111.model.Crs.domains (α := α) crs) 0 with
    | some own =>
      return (← some ((Gen.iso19111.factory.extent_of (α := α)) own))
    | _ =>
      pure ()
    let mut extent : (Option (Gen.iso19111.model.ObjectDomain α)) := none
    for component in Gen.iso19111.model.CompoundCRS.components' (α := α) compound do
      let some part := (rec') component
        | continue
      let mut t'4 : (Gen.iso19111.model.ObjectDomain α) := default
      match extent with
      | none =>
        t'4 := part
      | some sofar =>
        let t'7 ← (Gen.iso19111.factory.intersect_extents (α := α)) sofar part
        t'4 := t'7
      extent := some t'4
    return (← extent)
  | _ =>
    pure ()
  Option.map (Gen.iso19111.factory.extent_of (α := α)) (Rs.getO (Gen.iso19111.model.Crs.domains (α := α) crs) 0)

@[nospecialize] def Gen.iso19111.factory.crs_extent.deep {α : Type} [Num α] (n : Nat) : ∀ (crs : (Gen.iso19111.model.Crs α)), (Option (Gen.iso19111.model.ObjectDomain α)) :=
  match n with
  | 0 => fun crs => default
  | n + 1 => fun crs => Gen.iso19111.factory.crs_extent.once (α := α) (Gen.iso19111.factory.crs_extent.deep (α := α) n) crs

@[nospecialize] def Gen.iso19111.factory.crs_extent {α : Type} [Num α] (crs : (Gen.iso19111.model.Crs α)) : (Option (Gen.iso19111.model.ObjectDomain α)) :=
  Gen.iso19111.factory.crs_extent.once (α := α) (Gen.iso19111.factory.crs_extent.deep (α := α) Rs.loopFuel) crs

@[nospecialize] def Gen.iso19111.factory.geodetic_of_crs {α : Type} [Num α] (crs : (Gen.iso19111.model.Crs α)) : (Option (Gen.iso19111.model.GeodeticCRS α)) :=
  match crs with | Gen.iso19111.model.Crs.Geographic geographic => some (Gen.iso19111.model.GeodeticCRS.Geographic geographic) | Gen.iso19111.model.Crs.Geodetic geodetic => some geodetic | _ => none

structure Gen.iso19111.factory.Filtered (α : Type) where
  operations : (Array (Gen.iso19111.model.CoordinateOperation α))
  contains_area_without_grid : Bool
deriving Inhabited

@[nospecialize] def Gen.iso19111.factory.useless_pivot {α : Type} [Num α] (operation : (Gen.iso19111.model.CoordinateOperation α)) (source : (String × String)) (target : (String × String)) : Bool := Id.run do
  let Gen.iso19111.model.CoordinateOperation.Concatenated concatenated := operation
    | return false
  let steps := concatenated.steps
  return (Rs.slice steps 0 (Rs.imax 0 (Rs.imin (2 ^ 64 - 1) ((Int.ofNat steps.size) - (1 : Int))))).any (fun (step : (Gen.iso19111.model.ConcatenatedStep α)) => (Option.map (fun (crs : (Gen.iso19111.model.Crs α)) => (let ids := Gen.iso19111.model.Crs.identifiers (α := α) crs; (decide ((Int.ofNat ids.size) = (1 : Int))) && (((decide ((Gen.iso19111.model.Identifier.code_space' (α := α) (Rs.idx ids (0 : Int))) = source.1)) && (decide ((Gen.iso19111.model.Identifier.code' (α := α) (Rs.idx ids (0 : Int))) = source.2))) || ((decide ((Gen.iso19111.model.Identifier.code_space' (α := α) (Rs.idx ids (0 : Int))) = target.1)) && (decide ((Gen.iso19111.model.Identifier.code' (α := α) (Rs.idx ids (0 : Int))) = target.2)))))) (Gen.iso19111.model.CoordinateOperation.target_crs (α := α) step.operation)).getD false)

@[nospecialize] def Gen.iso19111.factory.identity_of {α : Type} [Num α] (crs : (Gen.iso19111.model.Crs α)) : (String × String) :=
  (Option.map (fun (identifier : Gen.iso19111.model.Identifier) => (Gen.iso19111.model.Identifier.code_space' (α := α) identifier, Gen.iso19111.model.Identifier.code' (α := α) identifier)) (Rs.getO (Gen.iso19111.model.Crs.identifiers (α := α) crs) 0)).getD ("", "")

@[nospecialize] def Gen.iso19111.factory.axis_count {α : Type} [Num α] (crs : (Gen.iso19111.model.Crs α)) : Int :=
  match crs with | Gen.iso19111.model.Crs.Geodetic (Gen.iso19111.model.GeodeticCRS.Geocentric _) => (3 : Int) | other => (Option.map (fun (geographic : (Gen.iso19111.model.GeographicCRS α)) => Int.ofNat (Gen.iso19111.model.EllipsoidalCS.axes' (α := α) (Gen.iso19111.model.GeographicCRS.coordinate_system' (α := α) geographic)).size) ((Gen.iso19111.factory.geographic_of (α := α)) other)).getD (0 : Int)

@[nospecialize] def Gen.iso19111.factory.derived_from_identifier {α : Type} [Num α] (operation : (Gen.iso19111.model.CoordinateOperation α)) : (Gen.iso19111.model.CoordinateOperation α) := Id.run do
  let mut operation := operation
  let (identifiers, keeps_forward) := match operation with | Gen.iso19111.model.CoordinateOperation.Conversion conversion => (conversion.identified.identifiers, conversion.inverted) | Gen.iso19111.model.CoordinateOperation.Transformation transformation => (transformation.identified.identifiers, transformation.inverted) | Gen.iso19111.model.CoordinateOperation.Concatenated concatenated => (concatenated.identified.identifiers, false)
  if (Int.ofNat identifiers.size) = (1 : Int) then
    let identifier := Rs.idx identifiers (0 : Int)
    let code_space := Gen.iso19111.model.Identifier.code_space' (α := α) identifier
    if ¬ ((Rs.contains code_space (Rs.pStr "DERIVED_FROM")) = true) then
      let forward := ((Rs.stripPrefix code_space (Rs.pStr "INVERSE(")).bind (fun (rest : String) => Rs.stripSuffix rest (Rs.pChar ')'))).filter (fun (_ : String) => keeps_forward)
      let derived := match forward with | some authority => "INVERSE(DERIVED_FROM(" ++ authority ++ "))" | none => "DERIVED_FROM(" ++ code_space ++ ")"
      let kept := #[(Gen.iso19111.model.Identifier.new (α := α)) derived (Gen.iso19111.model.Identifier.code' (α := α) identifier)]
      match operation with
      | Gen.iso19111.model.CoordinateOperation.Conversion conversion =>
        let mut conversion := conversion
        conversion := ({ conversion with identified := ({ conversion.identified with identifiers := kept } : (Gen.iso19111.model.Identified α)) } : (Gen.iso19111.model.Conversion α))
        operation := Gen.iso19111.model.CoordinateOperation.Conversion conversion
      | Gen.iso19111.model.CoordinateOperation.Transformation transformation =>
        let mut transformation := transformation
        transformation := ({ transformation with identified := ({ transformation.identified with identifiers := kept } : (Gen.iso19111.model.Identified α)) } : (Gen.iso19111.model.Transformation α))
        operation := Gen.iso19111.model.CoordinateOperation.Transformation transformation
      | Gen.iso19111.model.CoordinateOperation.Concatenated concatenated =>
        let mut concatenated := concatenated
        concatenated := ({ concatenated with identified := ({ concatenated.identified with identifiers := kept } : (Gen.iso19111.model.Identified α)) } : (Gen.iso19111.model.ConcatenatedOperation α))
        operation := Gen.iso19111.model.CoordinateOperation.Concatenated concatenated
  return operation

@[nospecialize] def Gen.iso19111.factory.is_ignf {α : Type} [Num α] (crs : (Gen.iso19111.model.Crs α)) : Bool :=
  (Option.map (fun (identifier : Gen.iso19111.model.Identifier) => decide ((Gen.iso19111.model.Identifier.code_space' (α := α) identifier) = "IGNF")) (Rs.getO (Gen.iso19111.model.Crs.identifiers (α := α) crs) 0)).getD false

@[nospecialize] def Gen.iso19111.factory.only_results_with_proj_step {α : Type} [Num α] (operations : (Array (Gen.iso19111.model.CoordinateOperation α))) : Bool :=
  (operations.all (fun (operation : (Gen.iso19111.model.CoordinateOperation α)) => (Id.run do
          let Gen.iso19111.model.CoordinateOperation.Concatenated concatenated := operation
            | return false
          return concatenated.steps.any (fun (step : (Gen.iso19111.model.ConcatenatedStep α)) => (Option.map (fun (id' : Gen.iso19111.model.Identifier) => match Gen.iso19111.model.Identifier.code_space' (α := α) id' with | "PROJ" | "INVERSE(PROJ)" | "DERIVED_FROM(PROJ)" => true | _ => false) (Rs.getO (Gen.iso19111.model.CoordinateOperation.identifiers (α := α) step.operation) 0)).getD false))))

@[nospecialize] def Gen.iso19111.factory.ensemble_of {α : Type} [Num α] (crs : (Gen.iso19111.model.Crs α)) : (Option (Gen.iso19111.model.DatumEnsemble α)) :=
  match crs with | Gen.iso19111.model.Crs.Geographic geographic => Gen.iso19111.model.GeographicCRS.datum_ensemble (α := α) geographic | Gen.iso19111.model.Crs.Geodetic geodetic => Gen.iso19111.model.GeodeticCRS.datum_ensemble (α := α) geodetic | _ => none

@[nospecialize] def Gen.iso19111.factory.frame_identity {α : Type} [Num α] (frame : (Gen.iso19111.model.GeodeticReferenceFrame α)) : (Option (String × String)) :=
  Option.map (fun (identifier : Gen.iso19111.model.Identifier) => (Gen.iso19111.model.Identifier.code_space' (α := α) identifier, Gen.iso19111.model.Identifier.code' (α := α) identifier)) (Rs.getO (Gen.iso19111.model.GeodeticReferenceFrame.identifiers (α := α) frame) 0)

@[nospecialize] def Gen.iso19111.factory.geodetic_nature {α : Type} [Num α] (crs : (Gen.iso19111.model.Crs α)) : Gen.iso19111.factory.GeodeticNature :=
  (let t'1 := (Gen.iso19111.factory.geographic_of (α := α)) crs; match t'1 with | some geographic => (if ((Int.ofNat (Gen.iso19111.model.EllipsoidalCS.axes' (α := α) (Gen.iso19111.model.GeographicCRS.coordinate_system' (α := α) geographic)).size) = (2 : Int)) then Gen.iso19111.factory.GeodeticNature.Geographic2D else (match t'1 with | some _ => Gen.iso19111.factory.GeodeticNature.Geographic3D | none => Gen.iso19111.factory.GeodeticNature.Geocentric | _ => default)) | _ => (match t'1 with | some _ => Gen.iso19111.factory.GeodeticNature.Geographic3D | none => Gen.iso19111.factory.GeodeticNature.Geocentric | _ => default))

@[nospecialize] def Gen.iso19111.factory.interpolation_of {α : Type} [Num α] (operation : (Gen.iso19111.model.CoordinateOperation α)) : (Option (Gen.iso19111.model.Crs α)) :=
  match operation with | Gen.iso19111.model.CoordinateOperation.Conversion conversion => Gen.iso19111.model.Conversion.interpolation_crs (α := α) conversion | Gen.iso19111.model.CoordinateOperation.Transformation transformation => Gen.iso19111.model.Transformation.interpolation_crs (α := α) transformation | Gen.iso19111.model.CoordinateOperation.Concatenated concatenated => Gen.iso19111.model.ConcatenatedOperation.interpolation_crs (α := α) concatenated

@[nospecialize] def Gen.iso19111.factory.same_coordinate_system {α : Type} [Num α] (left : (Gen.iso19111.model.Crs α)) (right : (Gen.iso19111.model.Crs α)) : Bool :=
  (let axes := fun (crs : (Gen.iso19111.model.Crs α)) => (Option.map (fun (geographic : (Gen.iso19111.model.GeographicCRS α)) => (Gen.iso19111.model.EllipsoidalCS.axes' (α := α) (Gen.iso19111.model.GeographicCRS.coordinate_system' (α := α) geographic)).map (fun (axis : (Gen.iso19111.model.Axis α)) => (Gen.iso19111.model.Axis.direction' (α := α) axis, Gen.iso19111.model.UnitOfMeasure.conversion_to_si (α := α) (Gen.iso19111.model.Axis.unit' (α := α) axis), "{:?}"))) ((Gen.iso19111.factory.geographic_of (α := α)) crs)).getD ((fun (_ : Unit) => #[]) ()); let (left_axes, right_axes) := (axes left, axes right); (decide ((Int.ofNat left_axes.size) = (Int.ofNat right_axes.size))) && ((left_axes.zip right_axes).all (fun ((a, b) : ((String × α × String) × (String × α × String))) => ((decide (a.1 = b.1)) && (decide (a.2.2 = b.2.2))) && (decide ((Num.abs (a.2.1 - b.2.1)) ≤ ((1.0e-10 : α) * (Num.abs a.2.1)))))))

@[nospecialize] def Gen.iso19111.factory.set_interpolation_of {α : Type} [Num α] (operation : (Gen.iso19111.model.CoordinateOperation α)) (crs : (Gen.iso19111.model.Crs α)) : (Gen.iso19111.model.CoordinateOperation α) := Id.run do
  let mut operation := operation
  let crs'1 := some crs
  match operation with
  | Gen.iso19111.model.CoordinateOperation.Conversion conversion =>
    let mut conversion := conversion
    conversion := ({ conversion with interpolation := crs'1 } : (Gen.iso19111.model.Conversion α))
    operation := Gen.iso19111.model.CoordinateOperation.Conversion conversion
  | Gen.iso19111.model.CoordinateOperation.Transformation transformation =>
    let mut transformation := transformation
    transformation := ({ transformation with interpolation := crs'1 } : (Gen.iso19111.model.Transformation α))
    operation := Gen.iso19111.model.CoordinateOperation.Transformation transformation
  | Gen.iso19111.model.CoordinateOperation.Concatenated concatenated =>
    let mut concatenated := concatenated
    concatenated := ({ concatenated with interpolation := crs'1 } : (Gen.iso19111.model.ConcatenatedOperation α))
    operation := Gen.iso19111.model.CoordinateOperation.Concatenated concatenated
  return operation

@[nospecialize] def Gen.iso19111.factory.is_geodetic {α : Type} [Num α] (crs : (Gen.iso19111.model.Crs α)) : Bool :=
  match crs with | Gen.iso19111.model.Crs.Geographic _ | Gen.iso19111.model.Crs.Geodetic (Gen.iso19111.model.GeodeticCRS.Geographic _) | Gen.iso19111.model.Crs.Geodetic (Gen.iso19111.model.GeodeticCRS.Geocentric _) => true | _ => false

@[nospecialize] def Gen.iso19111.factory.same_authority {α : Type} [Num α] (source : (Gen.iso19111.model.Crs α)) (base : (Gen.iso19111.model.GeodeticCRS α)) : Bool := Id.run do
  let base_ids := Gen.iso19111.model.GeodeticCRS.identifiers (α := α) base
  let some source_id := Rs.getO (Gen.iso19111.model.Crs.identifiers (α := α) source) 0
    | return false
  return base_ids.any (fun (identifier : Gen.iso19111.model.Identifier) => (decide ((Gen.iso19111.model.Identifier.code_space' (α := α) identifier) = (Gen.iso19111.model.Identifier.code_space' (α := α) source_id))) && (decide ((Gen.iso19111.model.Identifier.code' (α := α) identifier) = (Gen.iso19111.model.Identifier.code' (α := α) source_id))))

@[nospecialize] def Gen.iso19111.factory.remove_synthetic_null_transforms {α : Type} [Num α] (operations : (Array (Gen.iso19111.model.CoordinateOperation α))) (filtered : (Gen.iso19111.factory.Filtered α)) : (Array (Gen.iso19111.model.CoordinateOperation α)) := Id.run do
  let mut operations := operations
  let synthetic_last := (Option.map (fun (operation : (Gen.iso19111.model.CoordinateOperation α)) => (Gen.iso19111.model.CoordinateOperation.has_ballpark_transformation (α := α) operation) || ((Gen.iso19111.select.is_null_transformation (α := α)) (Gen.iso19111.model.CoordinateOperation.name (α := α) operation))) (operations.back?)).getD false
  if ((filtered.contains_area_without_grid = true) ∧ ((Int.ofNat operations.size) > (1 : Int))) ∧ (synthetic_last = true) then
    let t'1 := operations.back?
    operations := operations.pop
  return operations

@[nospecialize] def Gen.iso19111.factory.transformation_step_count {α : Type} [Num α] (operation : (Gen.iso19111.model.CoordinateOperation α)) : Int :=
  (let t'1 := operation; match t'1 with | Gen.iso19111.model.CoordinateOperation.Concatenated concatenated => (if (concatenated.proj_based.isNone = true) then (Int.ofNat ((Gen.iso19111.model.ConcatenatedOperation.steps' (α := α) concatenated).filter (fun (step : (Gen.iso19111.model.ConcatenatedStep α)) => !(match step.operation with | Gen.iso19111.model.CoordinateOperation.Conversion _ => true | _ => false))).size) else (match t'1 with | _ => (1 : Int))) | _ => (match t'1 with | _ => (1 : Int)))

@[nospecialize] def Gen.iso19111.factory.use_only_replaced_operations {α : Type} [Num α] (operations : (Array (Gen.iso19111.model.CoordinateOperation α))) : Bool :=
  operations.all (fun (operation : (Gen.iso19111.model.CoordinateOperation α)) => Rs.contains (Gen.iso19111.model.CoordinateOperation.remarks (α := α) operation) (Rs.pStr "Replaced by"))

@[nospecialize] def Gen.iso19111.factory.point_motion_with_epochs {α : Type} [Num α] (transformation : (Gen.iso19111.model.Transformation α)) (source_epoch : α) (target_epoch : α) : (Gen.iso19111.model.Transformation α) := Id.run do
  let mut transformation := transformation
  transformation := ({ transformation with source_epoch := some source_epoch } : (Gen.iso19111.model.Transformation α))
  transformation := ({ transformation with target_epoch := some target_epoch } : (Gen.iso19111.model.Transformation α))
  transformation := ({ transformation with identified := ({ transformation.identified with name := transformation.identified.name ++ " from epoch " ++ (Num.disp ((Gen.iso19111.json.rounded_epoch_in_decimal_year (α := α)) source_epoch)) ++ " to epoch " ++ (Num.disp ((Gen.iso19111.json.rounded_epoch_in_decimal_year (α := α)) target_epoch)) } : (Gen.iso19111.model.Identified α)) } : (Gen.iso19111.model.Transformation α))
  return transformation

@[nospecialize] def Gen.iso19111.factory.canonical_or_self {α : Type} [Num α] (crs : (Gen.iso19111.model.Crs α)) : (Gen.iso19111.model.Crs α) :=
  match Gen.iso19111.model.Crs.canonical_bound_crs (α := α) crs with | some bound => Gen.iso19111.model.Crs.Bound bound | none => crs

@[nospecialize] def Gen.iso19111.factory.base_ellipsoid.once {α : Type} [Num α] (rec' : ∀ (crs : (Gen.iso19111.model.Crs α)), (Option (Gen.iso19111.model.Ellipsoid α))) (crs : (Gen.iso19111.model.Crs α)) : (Option (Gen.iso19111.model.Ellipsoid α)) :=
  match crs with | Gen.iso19111.model.Crs.Geographic crs'1 => Gen.iso19111.model.GeographicCRS.ellipsoid (α := α) crs'1 | Gen.iso19111.model.Crs.Geodetic crs'2 => Gen.iso19111.model.GeodeticCRS.ellipsoid (α := α) crs'2 | Gen.iso19111.model.Crs.Projected crs'3 => Gen.iso19111.model.GeodeticCRS.ellipsoid (α := α) (Gen.iso19111.model.ProjectedCRS.base_crs (α := α) crs'3) | Gen.iso19111.model.Crs.DerivedProjected crs'4 => Gen.iso19111.model.GeodeticCRS.ellipsoid (α := α) (Gen.iso19111.model.ProjectedCRS.base_crs (α := α) (Gen.iso19111.model.DerivedProjectedCRS.base_crs (α := α) crs'4)) | Gen.iso19111.model.Crs.Bound crs'5 => (rec') (Gen.iso19111.model.BoundCRS.source_crs (α := α) crs'5) | _ => none

@[nospecialize] def Gen.iso19111.factory.base_ellipsoid.deep {α : Type} [Num α] (n : Nat) : ∀ (crs : (Gen.iso19111.model.Crs α)), (Option (Gen.iso19111.model.Ellipsoid α)) :=
  match n with
  | 0 => fun crs => default
  | n + 1 => fun crs => Gen.iso19111.factory.base_ellipsoid.once (α := α) (Gen.iso19111.factory.base_ellipsoid.deep (α := α) n) crs

@[nospecialize] def Gen.iso19111.factory.base_ellipsoid {α : Type} [Num α] (crs : (Gen.iso19111.model.Crs α)) : (Option (Gen.iso19111.model.Ellipsoid α)) :=
  Gen.iso19111.factory.base_ellipsoid.once (α := α) (Gen.iso19111.factory.base_ellipsoid.deep (α := α) Rs.loopFuel) crs

@[nospecialize] def Gen.iso19111.factory.check_same_celestial_body {α : Type} [Num α] (source : (Gen.iso19111.model.Crs α)) (target : (Gen.iso19111.model.Crs α)) : (Except Gen.iso19111.model.FactoryError Unit) := do
  let NON_EARTH_BODY : String := "Non-Earth body"
  let (some from', some to) := ((Gen.iso19111.factory.base_ellipsoid (α := α)) source, (Gen.iso19111.factory.base_ellipsoid (α := α)) target)
    | return ()
  let (from_body, to_body) := (Gen.iso19111.model.Ellipsoid.celestial_body (α := α) from', Gen.iso19111.model.Ellipsoid.celestial_body (α := α) to)
  if (from_body = to_body) ∧ (from_body ≠ NON_EARTH_BODY) then
    return ()
  let named_apart := ((decide (from_body ≠ to_body)) && (decide (from_body ≠ NON_EARTH_BODY))) && (decide (to_body ≠ NON_EARTH_BODY))
  let to_axis := Gen.iso19111.model.Measure.si_value (α := α) (Gen.iso19111.model.Ellipsoid.semi_major_axis (α := α) to)
  let far_apart := decide ((Num.abs ((Gen.iso19111.model.Measure.si_value (α := α) (Gen.iso19111.model.Ellipsoid.semi_major_axis (α := α) from')) - to_axis)) > ((Gen.iso19111.wkt_import.BODY_RELATIVE (α := α) : α) * to_axis))
  if (¬ (named_apart = true)) ∧ (¬ (far_apart = true)) then
    return ()
  let ignore := (Gen.outside.var (α := α)) "PROJ_IGNORE_CELESTIAL_BODY"
  match ignore with
  | .ok value =>
    if ¬ ((#["NO", "FALSE", "OFF"].any (fun (off : String) => Rs.eqIgnoreCase value off)) = true) then
      return ()
  | _ =>
    pure ()
  let mut message := "Source and target ellipsoid do not belong to the same celestial body (" ++ from_body ++ " vs " ++ to_body ++ ")."
  if ignore.toOption.isNone = true then
    message := message ++ " You may override this check by setting the PROJ_IGNORE_CELESTIAL_BODY environment variable to YES."
  throw (Gen.iso19111.model.FactoryError.Unsupported message)

@[nospecialize] def Gen.iso19111.factory.semi_minor_si {α : Type} [Num α] (ellipsoid : (Gen.iso19111.model.Ellipsoid α)) : α := Id.run do
  match Gen.iso19111.model.Ellipsoid.semi_minor_axis (α := α) ellipsoid with
  | some minor =>
    return Gen.iso19111.model.Measure.si_value (α := α) minor
  | _ =>
    pure ()
  let major := Gen.iso19111.model.Measure.si_value (α := α) (Gen.iso19111.model.Ellipsoid.semi_major_axis (α := α) ellipsoid)
  let flattening := Gen.iso19111.model.Ellipsoid.inverse_flattening' (α := α) ellipsoid
  if Num.eq flattening (0.0 : α) then
    return major
  else
    return major * ((1.0 : α) - ((1.0 : α) / flattening))

@[nospecialize] def Gen.iso19111.factory.auth_name_code_in {α : Type} [Num α] (list : (Array ((Gen.iso19111.model.Crs α) × Int))) (params : (Array String)) (prefix' : String) : (String × (Array String)) := Id.run do
  let mut params := params
  let first_identifier := (fun (crs : (Gen.iso19111.model.Crs α)) => (do
          let t'1 ← match crs with | Gen.iso19111.model.Crs.Bound bound => Rs.getO (Gen.iso19111.model.Crs.identifiers (α := α) (Gen.iso19111.model.BoundCRS.source_crs (α := α) bound)) 0 | other => Rs.getO (Gen.iso19111.model.Crs.identifiers (α := α) other) 0
          let identifier := t'1
          some (Gen.iso19111.model.Identifier.code_space' (α := α) identifier, Gen.iso19111.model.Identifier.code' (α := α) identifier)))
  let ids := list.filterMap (fun ((crs, _) : ((Gen.iso19111.model.Crs α) × Int)) => first_identifier crs)
  let authorities := (ids.map (fun ((space, _) : (String × String)) => space)).foldl (fun m x => Rs.setPut (some Rs.cmpS) m x) #[]
  let mut sql := "("
  for (index, authority) in authorities.mapIdx fun k x => ((k : Int), x) do
    if index > (0 : Int) then
      sql := sql ++ " OR "
    sql := sql ++ ("( " ++ prefix' ++ "auth_name = ? AND " ++ prefix' ++ "code IN (")
    params := params.push authority
    let mut first := true
    for (space, code) in ids do
      if space = authority then
        if ¬ (first = true) then
          sql := sql.push ','
        first := false
        sql := sql.push '?'
        params := params.push code
    sql := sql ++ "))"
  sql := sql.push ')'
  return (sql, params)

@[nospecialize] def Gen.iso19111.factory.conversion_measure_by_name {α : Type} [Num α] (conversion : (Gen.iso19111.model.Conversion α)) (name : String) : (Option (Gen.iso19111.model.Measure α)) := do
  let t'1 ← (Gen.iso19111.model.Conversion.parameters' (α := α) conversion).find? (fun (parameter : (Gen.iso19111.model.Parameter α)) => (Gen.iso19111.equiv.equivalent_name_bigger_differences (α := α)) name (Gen.iso19111.model.Parameter.name' (α := α) parameter))
  let parameter := t'1
  match Gen.iso19111.model.Parameter.value' (α := α) parameter with
  | Gen.iso19111.model.ParameterValue.Measure measure =>
    some measure
  | _ =>
    none

@[nospecialize] def Gen.iso19111.factory.geographic_with_other_axis_order {α : Type} [Num α] (crs : (Gen.iso19111.model.GeographicCRS α)) : (Option (Gen.iso19111.model.GeographicCRS α)) := Id.run do
  let axes := Gen.iso19111.model.EllipsoidalCS.axes' (α := α) (Gen.iso19111.model.GeographicCRS.coordinate_system' (α := α) crs)
  if (Int.ofNat axes.size) < (2 : Int) then
    return none
  if ¬ ((match (Gen.iso19111.model.Axis.direction' (α := α) (Rs.idx axes (0 : Int)), Gen.iso19111.model.Axis.direction' (α := α) (Rs.idx axes (1 : Int))) with | ("east", "north") | ("north", "east") => true | _ => false) = true) then
    return none
  let mut swapped := crs
  swapped := ({ swapped with coordinate_system := ({ swapped.coordinate_system with axes := Rs.setIdx (Rs.setIdx swapped.coordinate_system.axes (0 : Int) (Rs.idx swapped.coordinate_system.axes (1 : Int))) (1 : Int) (Rs.idx swapped.coordinate_system.axes (0 : Int)) } : (Gen.iso19111.model.EllipsoidalCS α)) } : (Gen.iso19111.model.GeographicCRS α))
  swapped := ({ swapped with coordinate_system := ({ swapped.coordinate_system with axes := Rs.slice swapped.coordinate_system.axes 0 (2 : Int) } : (Gen.iso19111.model.EllipsoidalCS α)) } : (Gen.iso19111.model.GeographicCRS α))
  return some swapped

@[nospecialize] def Gen.iso19111.factory.projection_mapping {α : Type} [Num α] (method_code : Int) (name : String) : (Option Gen.iso19111.parammap.MethodMap) :=
  ((Gen.iso19111.parammap.PROJECTION_METHODS (α := α) : (Array Gen.iso19111.parammap.MethodMap)) ++ (Gen.iso19111.parammap.OTHER_METHODS (α := α) : (Array Gen.iso19111.parammap.MethodMap))).find? (fun (mapping : Gen.iso19111.parammap.MethodMap) => ((decide (method_code ≠ (0 : Int))) && (decide (mapping.epsg_code = method_code))) || ((Gen.iso19111.equiv.equivalent_name_bigger_differences (α := α)) mapping.wkt2_name name))

@[nospecialize] def Gen.iso19111.factory.wkt1_gdal_method_name {α : Type} [Num α] (method_code : Int) (name : String) : (Option String) := Id.run do
  if method_code = (Gen.iso19111.factory.EPSG_METHOD_POPULAR_VISUALISATION_PSEUDO_MERCATOR (α := α) : Int) then
    return some "Mercator_1SP"
  return ((Gen.iso19111.factory.projection_mapping (α := α)) method_code name).bind (fun (mapping : Gen.iso19111.parammap.MethodMap) => mapping.wkt1_name)

@[nospecialize] def Gen.iso19111.factory.with_epochs {α : Type} [Num α] (operation : (Gen.iso19111.model.CoordinateOperation α)) (source_epoch : (Option α)) (target_epoch : (Option α)) : (Gen.iso19111.model.CoordinateOperation α) := Id.run do
  match operation with
  | Gen.iso19111.model.CoordinateOperation.Transformation transformation =>
    let mut transformation := transformation
    transformation := ({ transformation with source_epoch := source_epoch } : (Gen.iso19111.model.Transformation α))
    transformation := ({ transformation with target_epoch := target_epoch } : (Gen.iso19111.model.Transformation α))
    return Gen.iso19111.model.CoordinateOperation.Transformation transformation
  | Gen.iso19111.model.CoordinateOperation.Concatenated concatenated =>
    let mut concatenated := concatenated
    concatenated := ({ concatenated with source_epoch := source_epoch } : (Gen.iso19111.model.ConcatenatedOperation α))
    concatenated := ({ concatenated with target_epoch := target_epoch } : (Gen.iso19111.model.ConcatenatedOperation α))
    return Gen.iso19111.model.CoordinateOperation.Concatenated concatenated
  | Gen.iso19111.model.CoordinateOperation.Conversion conversion =>
    let mut conversion := conversion
    conversion := ({ conversion with source_epoch := source_epoch } : (Gen.iso19111.model.Conversion α))
    conversion := ({ conversion with target_epoch := target_epoch } : (Gen.iso19111.model.Conversion α))
    return Gen.iso19111.model.CoordinateOperation.Conversion conversion

@[nospecialize] def Gen.iso19111.factory.AuthorityObject.is_deprecated {α : Type} [Num α] (self : (Gen.iso19111.factory.AuthorityObject α)) : Bool :=
  match self with | Gen.iso19111.factory.AuthorityObject.Crs crs => Gen.iso19111.model.Crs.is_deprecated (α := α) crs | Gen.iso19111.factory.AuthorityObject.Ellipsoid object => object.identified.deprecated | Gen.iso19111.factory.AuthorityObject.Datum (Gen.iso19111.model.Datum.Geodetic object) => object.identified.deprecated | Gen.iso19111.factory.AuthorityObject.Datum (Gen.iso19111.model.Datum.Vertical object) => object.identified.deprecated | Gen.iso19111.factory.AuthorityObject.Datum (Gen.iso19111.model.Datum.Engineering object) => object.identified.deprecated | Gen.iso19111.factory.AuthorityObject.DatumEnsemble object => object.identified.deprecated | Gen.iso19111.factory.AuthorityObject.Extent _ | Gen.iso19111.factory.AuthorityObject.Unit _ | Gen.iso19111.factory.AuthorityObject.PrimeMeridian _ | Gen.iso19111.factory.AuthorityObject.Operation _ => false

end ProjModel
