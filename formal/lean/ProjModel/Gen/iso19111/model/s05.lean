-- Written by formal/extract from src/iso19111/model.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.iso19111.bound_import.s04
import ProjModel.Gen.iso19111.buildop.s00
import ProjModel.Gen.iso19111.buildop.s01
import ProjModel.Gen.iso19111.buildop.transformations.s00
import ProjModel.Gen.iso19111.buildop.transformations.s01
import ProjModel.Gen.iso19111.buildop.transformations.s03
import ProjModel.Gen.iso19111.buildop.transformations.s04
import ProjModel.Gen.iso19111.convmethod.s04
import ProjModel.Gen.iso19111.equiv.s00
import ProjModel.Gen.iso19111.equiv.s02
import ProjModel.Gen.iso19111.equiv.s04
import ProjModel.Gen.iso19111.factory.s00
import ProjModel.Gen.iso19111.factory.s03
import ProjModel.Gen.iso19111.factory.s04
import ProjModel.Gen.iso19111.geodetic_ops.s00
import ProjModel.Gen.iso19111.geodetic_ops.s04
import ProjModel.Gen.iso19111.identify.s04
import ProjModel.Gen.iso19111.json.s00
import ProjModel.Gen.iso19111.json.s01
import ProjModel.Gen.iso19111.json.s04
import ProjModel.Gen.iso19111.model.s00
import ProjModel.Gen.iso19111.model.s01
import ProjModel.Gen.iso19111.model.s02
import ProjModel.Gen.iso19111.model.s03
import ProjModel.Gen.iso19111.normalize.s04
import ProjModel.Gen.iso19111.pipeline.s01
import ProjModel.Gen.iso19111.wkt.s00
import ProjModel.Gen.iso19111.wkt.s04

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.iso19111.model.Conversion.inverse_by_method {α : Type} [Num α] (self : (Gen.iso19111.model.Conversion α)) : (Option (Gen.iso19111.model.Conversion α)) := do
  if self.inverted = true then
    return (← none)
  let code := Gen.iso19111.model.OperationMethod.epsg_number (α := α) self.method
  if (code = (9843 : Int)) ∨ (code = (9844 : Int)) then
    let kind := if code = (9844 : Int) then Gen.iso19111.buildop.AxisOrderReversal.Geographic3d else Gen.iso19111.buildop.AxisOrderReversal.TwoD
    let t'1 ← ((Gen.iso19111.model.Conversion.create_axis_order_reversal (α := α)) kind).toOption
    let inverse := t'1
    return (← some (match (Gen.iso19111.model.Conversion.target_crs (α := α) self, Gen.iso19111.model.Conversion.source_crs (α := α) self) with | (some source, some target) => Gen.iso19111.model.Conversion.with_endpoints (α := α) inverse source target | _ => inverse))
  let name := (Gen.iso19111.geodetic_ops.inverse_operation_name (α := α)) (Gen.iso19111.model.Conversion.name (α := α) self) (Gen.iso19111.model.Conversion.source_crs (α := α) self) (Gen.iso19111.model.Conversion.target_crs (α := α) self) Gen.iso19111.geodetic_ops.NamedOperationKind.Conversion
  let props := Gen.iso19111.buildop.OpProps.name' (α := α) (Gen.iso19111.buildop.OpProps.new (α := α)) name
  let mut t'2 : (Gen.iso19111.model.Conversion α) := default
  match code with
  | 1069 =>
    let t'4 ← (self.parameters.find? (fun (parameter : (Gen.iso19111.model.Parameter α)) => decide ((Gen.iso19111.model.Parameter.code' (α := α) parameter) = "1051"))).bind (fun (parameter : (Gen.iso19111.model.Parameter α)) => match Gen.iso19111.model.Parameter.value' (α := α) parameter with | Gen.iso19111.model.ParameterValue.Measure measure => some (Gen.iso19111.model.Measure.si_value (α := α) measure) | _ => none)
    let factor := t'4
    if Num.eq factor (0.0 : α) then
      return (← none)
    let t'5 ← ((Gen.iso19111.model.Conversion.create_change_vertical_unit (α := α)) props ((1.0 : α) / factor)).toOption
    t'2 := t'5
  | 1104 =>
    let t'7 ← ((Gen.iso19111.model.Conversion.create_change_vertical_unit_no_conv_factor (α := α)) props).toOption
    t'2 := t'7
  | 1068 =>
    let t'9 ← ((Gen.iso19111.model.Conversion.create_height_depth_reversal (α := α)) props).toOption
    t'2 := t'9
  | 9602 =>
    let t'11 ← ((Gen.iso19111.model.Conversion.create_geographic_geocentric (α := α)) props).toOption
    t'2 := t'11
  | _ =>
    return (← none)
  let mut inverse := t'2
  inverse := ({ inverse with identified := ({ inverse.identified with domains := self.identified.domains } : (Gen.iso19111.model.Identified α)) } : (Gen.iso19111.model.Conversion α))
  for identifier in self.identified.identifiers do
    let mut identifier'13 := identifier
    identifier'13 := ({ identifier'13 with code_space := (Gen.iso19111.buildop.inverse_code_space (α := α)) identifier'13.code_space } : Gen.iso19111.model.Identifier)
    inverse := ({ inverse with identified := ({ inverse.identified with identifiers := inverse.identified.identifiers.push identifier'13 } : (Gen.iso19111.model.Identified α)) } : (Gen.iso19111.model.Conversion α))
  some (match (Gen.iso19111.model.Conversion.target_crs (α := α) self, Gen.iso19111.model.Conversion.source_crs (α := α) self) with | (some source, some target) => Gen.iso19111.model.Conversion.with_endpoints (α := α) inverse source target | _ => inverse)

@[nospecialize] def Gen.iso19111.model.Conversion.inverse {α : Type} [Num α] (self : (Gen.iso19111.model.Conversion α)) : (Gen.iso19111.model.Conversion α) := Id.run do
  match Gen.iso19111.model.Conversion.inverse_by_method (α := α) self with
  | some inverse =>
    return inverse
  | _ =>
    pure ()
  let mut inverse := self
  inverse := ({ inverse with inverted := !self.inverted } : (Gen.iso19111.model.Conversion α))
  inverse := ({ inverse with identified := ({ inverse.identified with name := (Gen.iso19111.geodetic_ops.inverse_operation_name (α := α)) (Gen.iso19111.model.Conversion.name (α := α) self) (Gen.iso19111.model.Conversion.source_crs (α := α) self) (Gen.iso19111.model.Conversion.target_crs (α := α) self) Gen.iso19111.geodetic_ops.NamedOperationKind.Conversion } : (Gen.iso19111.model.Identified α)) } : (Gen.iso19111.model.Conversion α))
  let t'3 := inverse.source
  inverse := ({ inverse with source := inverse.target } : (Gen.iso19111.model.Conversion α))
  inverse := ({ inverse with target := t'3 } : (Gen.iso19111.model.Conversion α))
  inverse := ({ inverse with source_epoch := none } : (Gen.iso19111.model.Conversion α))
  inverse := ({ inverse with target_epoch := none } : (Gen.iso19111.model.Conversion α))
  for t'5 in Rs.rangeI 0 (Int.ofNat inverse.identified.identifiers.size) do
    let t'8 := t'5
    inverse := ({ inverse with identified := ({ inverse.identified with identifiers := Rs.setIdx inverse.identified.identifiers t'8 ({ (Rs.idx inverse.identified.identifiers t'8) with code_space := (Gen.iso19111.buildop.inverse_code_space (α := α)) (Rs.idx inverse.identified.identifiers t'8).code_space } : Gen.iso19111.model.Identifier) } : (Gen.iso19111.model.Identified α)) } : (Gen.iso19111.model.Conversion α))
  return inverse

@[nospecialize] def Gen.iso19111.model.Transformation.inverse {α : Type} [Num α] (self : (Gen.iso19111.model.Transformation α)) : (Gen.iso19111.model.Transformation α) := Id.run do
  let mut inverse := self
  let changes_unit := (!self.inverted) && (decide ((Gen.iso19111.model.OperationMethod.epsg_number (α := α) self.method) = (1069 : Int)))
  let t'1 := inverse.forward
  inverse := ({ inverse with forward := none } : (Gen.iso19111.model.Transformation α))
  match t'1 with
  | some forward =>
    inverse := ({ inverse with version := forward.version } : (Gen.iso19111.model.Transformation α))
    inverse := ({ inverse with accuracy_text := forward.accuracy_text } : (Gen.iso19111.model.Transformation α))
    match forward.unit_change with
    | some parameters =>
      inverse := ({ inverse with parameters := parameters } : (Gen.iso19111.model.Transformation α))
    | _ =>
      pure ()
  | _ =>
    let t'6 := inverse.version
    inverse := ({ inverse with version := none } : (Gen.iso19111.model.Transformation α))
    inverse := ({ inverse with forward := some ({ version := t'6, accuracy_text := inverse.accuracy_text, unit_change := if changes_unit then some self.parameters else none } : (Gen.iso19111.model.ForwardFields α)) } : (Gen.iso19111.model.Transformation α))
    if changes_unit = true then
      let t'8 := Gen.iso19111.model.Transformation.invert_unit_factor (α := α) inverse
      inverse := t'8
    if (Gen.iso19111.model.OperationMethod.epsg_text (α := α) self.method) = "9601" then
      let t'10 := Gen.iso19111.model.Transformation.set_accuracy_zero (α := α) inverse
      inverse := t'10
  if (Gen.iso19111.model.Transformation.has_translation_inverse (α := α) self) = true then
    let t'12 := Gen.iso19111.model.Transformation.negate_values (α := α) inverse
    inverse := t'12
  else
    match Gen.iso19111.model.OperationMethod.proj_based_text (α := α) self.method with
    | some text =>
      inverse := ({ inverse with method := (Gen.iso19111.model.OperationMethod.proj_based (α := α)) ((Gen.iso19111.pipeline.inverted_string (α := α)) text) } : (Gen.iso19111.model.Transformation α))
    | _ =>
      if ((¬ (changes_unit = true)) ∧ (¬ (self.point_motion = true))) ∧ ((Gen.iso19111.model.OperationMethod.epsg_text (α := α) self.method) ≠ "9602") then
        inverse := ({ inverse with inverted := !self.inverted } : (Gen.iso19111.model.Transformation α))
  let t'15 := inverse.source
  inverse := ({ inverse with source := inverse.target } : (Gen.iso19111.model.Transformation α))
  inverse := ({ inverse with target := t'15 } : (Gen.iso19111.model.Transformation α))
  if (Gen.iso19111.model.Transformation.is_built_from_exports (α := α) self) = true then
    inverse := ({ inverse with source_epoch := none } : (Gen.iso19111.model.Transformation α))
    inverse := ({ inverse with target_epoch := none } : (Gen.iso19111.model.Transformation α))
  else
    let t'16 := inverse.source_epoch
    inverse := ({ inverse with source_epoch := inverse.target_epoch } : (Gen.iso19111.model.Transformation α))
    inverse := ({ inverse with target_epoch := t'16 } : (Gen.iso19111.model.Transformation α))
  inverse := ({ inverse with identified := ({ inverse.identified with name := if self.point_motion = true then ((Gen.iso19111.buildop.point_motion_name (α := α)) (Gen.iso19111.model.Transformation.name (α := α) self) inverse.source_epoch inverse.target_epoch) else ((Gen.iso19111.geodetic_ops.inverse_operation_name (α := α)) (Gen.iso19111.model.Transformation.name (α := α) self) (Gen.iso19111.model.Transformation.source_crs (α := α) self) (Gen.iso19111.model.Transformation.target_crs (α := α) self) Gen.iso19111.geodetic_ops.NamedOperationKind.Transformation) } : (Gen.iso19111.model.Identified α)) } : (Gen.iso19111.model.Transformation α))
  for t'18 in Rs.rangeI 0 (Int.ofNat inverse.identified.identifiers.size) do
    let t'21 := t'18
    inverse := ({ inverse with identified := ({ inverse.identified with identifiers := Rs.setIdx inverse.identified.identifiers t'21 ({ (Rs.idx inverse.identified.identifiers t'21) with code_space := (Gen.iso19111.buildop.inverse_code_space (α := α)) (Rs.idx inverse.identified.identifiers t'21).code_space } : Gen.iso19111.model.Identifier) } : (Gen.iso19111.model.Identified α)) } : (Gen.iso19111.model.Transformation α))
  return inverse

set_option genInjectivity false in
set_option genSizeOf false in
structure Gen.iso19111.model.ConcatenatedOperation.inverse.Cycle (α : Type) [Num α] where
  iso19111_model_ConcatenatedOperation_inverse : ∀ (self : (Gen.iso19111.model.ConcatenatedOperation α)), (Gen.iso19111.model.ConcatenatedOperation α)
  iso19111_model_CoordinateOperation_inverse : ∀ (self : (Gen.iso19111.model.CoordinateOperation α)), (Gen.iso19111.model.CoordinateOperation α)

@[nospecialize] def Gen.iso19111.model.ConcatenatedOperation.inverse.once {α : Type} [Num α] (rec' : Unit → Gen.iso19111.model.ConcatenatedOperation.inverse.Cycle α) (self : (Gen.iso19111.model.ConcatenatedOperation α)) : (Gen.iso19111.model.ConcatenatedOperation α) := Id.run do
  let steps := self.steps.reverse.map (fun (step : (Gen.iso19111.model.ConcatenatedStep α)) => ({ operation := (rec' ()).iso19111_model_CoordinateOperation_inverse step.operation, reverse := step.reverse } : (Gen.iso19111.model.ConcatenatedStep α)))
  let mut inverse := self
  inverse := ({ inverse with identified := ({ inverse.identified with name := if self.proj_based.isSome = true then ((Gen.iso19111.geodetic_ops.inverse_operation_name (α := α)) (Gen.iso19111.model.ConcatenatedOperation.name (α := α) self) (Gen.iso19111.model.ConcatenatedOperation.source_crs (α := α) self) (Gen.iso19111.model.ConcatenatedOperation.target_crs (α := α) self) Gen.iso19111.geodetic_ops.NamedOperationKind.ProjBased) else (if self.computed_name = true then (Rs.join (steps.map (fun (step : (Gen.iso19111.model.ConcatenatedStep α)) => Gen.iso19111.model.CoordinateOperation.name (α := α) step.operation)) " + ") else ((Gen.iso19111.geodetic_ops.inverse_operation_name (α := α)) (Gen.iso19111.model.ConcatenatedOperation.name (α := α) self) (Gen.iso19111.model.ConcatenatedOperation.source_crs (α := α) self) (Gen.iso19111.model.ConcatenatedOperation.target_crs (α := α) self) Gen.iso19111.geodetic_ops.NamedOperationKind.Concatenated)) } : (Gen.iso19111.model.Identified α)) } : (Gen.iso19111.model.ConcatenatedOperation α))
  inverse := ({ inverse with steps := steps } : (Gen.iso19111.model.ConcatenatedOperation α))
  inverse := ({ inverse with version := none } : (Gen.iso19111.model.ConcatenatedOperation α))
  match inverse.proj_based with
  | some proj_based =>
    let mut proj_based := proj_based
    proj_based := ({ proj_based with inverted := !proj_based.inverted } : (Gen.iso19111.model.ProjBased α))
    inverse := ({ inverse with proj_based := some proj_based } : (Gen.iso19111.model.ConcatenatedOperation α))
    inverse := ({ inverse with source_epoch := none } : (Gen.iso19111.model.ConcatenatedOperation α))
    inverse := ({ inverse with target_epoch := none } : (Gen.iso19111.model.ConcatenatedOperation α))
  | _ =>
    let t'3 := inverse.source_epoch
    inverse := ({ inverse with source_epoch := inverse.target_epoch } : (Gen.iso19111.model.ConcatenatedOperation α))
    inverse := ({ inverse with target_epoch := t'3 } : (Gen.iso19111.model.ConcatenatedOperation α))
  let t'4 := inverse.source
  inverse := ({ inverse with source := inverse.target } : (Gen.iso19111.model.ConcatenatedOperation α))
  inverse := ({ inverse with target := t'4 } : (Gen.iso19111.model.ConcatenatedOperation α))
  for t'6 in Rs.rangeI 0 (Int.ofNat inverse.identified.identifiers.size) do
    let t'9 := t'6
    inverse := ({ inverse with identified := ({ inverse.identified with identifiers := Rs.setIdx inverse.identified.identifiers t'9 ({ (Rs.idx inverse.identified.identifiers t'9) with code_space := (Gen.iso19111.buildop.inverse_code_space (α := α)) (Rs.idx inverse.identified.identifiers t'9).code_space } : Gen.iso19111.model.Identifier) } : (Gen.iso19111.model.Identified α)) } : (Gen.iso19111.model.ConcatenatedOperation α))
  return inverse

@[nospecialize] def Gen.iso19111.model.CoordinateOperation.inverse.once {α : Type} [Num α] (rec' : Unit → Gen.iso19111.model.ConcatenatedOperation.inverse.Cycle α) (self : (Gen.iso19111.model.CoordinateOperation α)) : (Gen.iso19111.model.CoordinateOperation α) :=
  match self with | Gen.iso19111.model.CoordinateOperation.Conversion operation => Gen.iso19111.model.CoordinateOperation.Conversion (Gen.iso19111.model.Conversion.inverse (α := α) operation) | Gen.iso19111.model.CoordinateOperation.Transformation operation => Gen.iso19111.model.CoordinateOperation.Transformation (Gen.iso19111.model.Transformation.inverse (α := α) operation) | Gen.iso19111.model.CoordinateOperation.Concatenated operation => Gen.iso19111.model.CoordinateOperation.Concatenated ((rec' ()).iso19111_model_ConcatenatedOperation_inverse operation)

@[nospecialize] def Gen.iso19111.model.ConcatenatedOperation.inverse.deep {α : Type} [Num α] (n : Nat) : Unit → Gen.iso19111.model.ConcatenatedOperation.inverse.Cycle α :=
  match n with
  | 0 => fun _ => {
      iso19111_model_ConcatenatedOperation_inverse := fun self => default
      iso19111_model_CoordinateOperation_inverse := fun self => default
    }
  | n + 1 => fun _ => {
      iso19111_model_ConcatenatedOperation_inverse := fun self => Gen.iso19111.model.ConcatenatedOperation.inverse.once (α := α) (Gen.iso19111.model.ConcatenatedOperation.inverse.deep (α := α) n) self
      iso19111_model_CoordinateOperation_inverse := fun self => Gen.iso19111.model.CoordinateOperation.inverse.once (α := α) (Gen.iso19111.model.ConcatenatedOperation.inverse.deep (α := α) n) self
    }

@[nospecialize] def Gen.iso19111.model.ConcatenatedOperation.inverse {α : Type} [Num α] (self : (Gen.iso19111.model.ConcatenatedOperation α)) : (Gen.iso19111.model.ConcatenatedOperation α) :=
  Gen.iso19111.model.ConcatenatedOperation.inverse.once (α := α) (Gen.iso19111.model.ConcatenatedOperation.inverse.deep (α := α) Rs.loopFuel) self

@[nospecialize] def Gen.iso19111.model.CoordinateOperation.inverse {α : Type} [Num α] (self : (Gen.iso19111.model.CoordinateOperation α)) : (Gen.iso19111.model.CoordinateOperation α) :=
  Gen.iso19111.model.CoordinateOperation.inverse.once (α := α) (Gen.iso19111.model.ConcatenatedOperation.inverse.deep (α := α) Rs.loopFuel) self

@[nospecialize] def Gen.iso19111.model.GeographicCRS.is_equivalent_to_with_database {α : Type} [Num α] (self : (Gen.iso19111.model.GeographicCRS α)) (other : (Gen.iso19111.model.GeographicCRS α)) (criterion : Gen.iso19111.equiv.Equivalence) (db : (Gen.iso19111.factory.DatabaseContext α)) : Bool := Id.run do
  if (Gen.iso19111.model.GeographicCRS.is_equivalent_to_with (α := α) self other criterion) = true then
    return true
  if criterion = Gen.iso19111.equiv.Equivalence.Strict then
    return false
  let (some left, some right) := ((Gen.iso19111.equiv.datum_frame (α := α)) self, (Gen.iso19111.equiv.datum_frame (α := α)) other)
    | return false
  let official := fun (name : String) => Option.map (fun (found : (String × String × String)) => found.1) (Gen.iso19111.factory.DatabaseContext.geodetic_datum_equivalent (α := α) db name)
  let same_official := match (official (Gen.iso19111.model.GeodeticReferenceFrame.name (α := α) left), official (Gen.iso19111.model.GeodeticReferenceFrame.name (α := α) right)) with | (some left_official, some right_official) => decide (left_official = right_official) | _ => false
  if ¬ ((same_official = true) ∨ (((Gen.iso19111.equiv.frame_names_equivalent_by_db (α := α)) left right db) = true)) then
    return false
  let mut renamed := other
  match renamed.datum with
  | some datum =>
    let mut datum := datum
    datum := ({ datum with identified := ({ datum.identified with name := Gen.iso19111.model.GeodeticReferenceFrame.name (α := α) left } : (Gen.iso19111.model.Identified α)) } : (Gen.iso19111.model.GeodeticReferenceFrame α))
    renamed := ({ renamed with datum := some datum } : (Gen.iso19111.model.GeographicCRS α))
  | _ =>
    match renamed.ensemble with
    | some ensemble =>
      let mut ensemble := ensemble
      ensemble := ({ ensemble with identified := ({ ensemble.identified with name := Gen.iso19111.model.GeodeticReferenceFrame.name (α := α) left } : (Gen.iso19111.model.Identified α)) } : (Gen.iso19111.model.DatumEnsemble α))
      renamed := ({ renamed with ensemble := some ensemble } : (Gen.iso19111.model.GeographicCRS α))
    | _ =>
      pure ()
  return Gen.iso19111.model.GeographicCRS.is_equivalent_to_with (α := α) self renamed criterion

@[nospecialize] def Gen.iso19111.model.ConcatenatedStep.oriented_operation {α : Type} [Num α] (self : (Gen.iso19111.model.ConcatenatedStep α)) : (Gen.iso19111.model.CoordinateOperation α) :=
  if self.reverse = true then (Gen.iso19111.model.CoordinateOperation.inverse (α := α) self.operation) else self.operation

@[nospecialize] def Gen.iso19111.model.VerticalCRS.identify_with {α : Type} [Num α] (self : (Gen.iso19111.model.VerticalCRS α)) (factory : (Option (Gen.iso19111.factory.AuthorityFactory α))) : (Array ((Gen.iso19111.model.Crs α) × Int)) := Id.run do
  let some factory'1 := factory
    | return #[]
  let db := Gen.iso19111.factory.AuthorityFactory.database_context (α := α) factory'1
  if ((Gen.iso19111.identify.compatible_authority (α := α)) (Gen.iso19111.model.VerticalCRS.identifiers (α := α) self) factory'1) = true then
    for identifier in Gen.iso19111.model.VerticalCRS.identifiers (α := α) self do
      if ¬ (((Gen.iso19111.factory.AuthorityFactory.authority' (α := α) factory'1).isEmpty = true) ∨ ((Gen.iso19111.model.Identifier.code_space' (α := α) identifier) = (Gen.iso19111.factory.AuthorityFactory.authority' (α := α) factory'1))) then
        continue
      let looked := Gen.iso19111.factory.AuthorityFactory.create_vertical_crs (α := α) ((Gen.iso19111.factory.AuthorityFactory.create (α := α)) db (Gen.iso19111.model.Identifier.code_space' (α := α) identifier)) (Gen.iso19111.model.Identifier.code' (α := α) identifier)
      match looked with
      | .ok found =>
        let confidence := if (Gen.iso19111.model.VerticalCRS.is_equivalent_to_with (α := α) self found Gen.iso19111.equiv.Equivalence.Equivalent) = true then (100 : Int) else (25 : Int)
        return #[(Gen.iso19111.model.Crs.Vertical found, confidence)]
      | _ =>
        pure ()
    return #[]
  let name := Gen.iso19111.model.VerticalCRS.name (α := α) self
  if ((name.isEmpty = true) ∨ ((Rs.eqIgnoreCase name "unknown") = true)) ∨ ((Rs.eqIgnoreCase name "unnamed") = true) then
    return #[]
  for mode in #[Gen.iso19111.factory.NameMatch.Exact, Gen.iso19111.factory.NameMatch.Approximate] do
    let .ok objects := Gen.iso19111.factory.AuthorityFactory.create_vertical_crs_by_name (α := α) factory'1 name mode
      | return #[]
    let mut hits : (Array ((Gen.iso19111.model.VerticalCRS α) × Int)) := #[]
    for found in objects do
      if (Gen.iso19111.model.VerticalCRS.is_equivalent_to_with (α := α) self found Gen.iso19111.equiv.Equivalence.Equivalent) = true then
        if (Gen.iso19111.model.VerticalCRS.name (α := α) found) = name then
          return #[(Gen.iso19111.model.Crs.Vertical found, (100 : Int))]
        hits := hits.push (found, (90 : Int))
      else
        hits := hits.push (found, (25 : Int))
    if ¬ (hits.isEmpty = true) then
      hits := Rs.sortBy (fun (a : ((Gen.iso19111.model.VerticalCRS α) × Int)) (b : ((Gen.iso19111.model.VerticalCRS α) × Int)) => Rs.cmpI b.2 a.2) hits
      return hits.map (fun ((crs, c) : ((Gen.iso19111.model.VerticalCRS α) × Int)) => (Gen.iso19111.model.Crs.Vertical crs, c))
  return #[]

@[nospecialize] def Gen.iso19111.model.Ellipsoid.export_to_json {α : Type} [Num α] (self : (Gen.iso19111.model.Ellipsoid α)) (db : (Gen.iso19111.factory.DatabaseContext α)) (format : Gen.iso19111.json.JsonFormat) : String := Id.run do
  let mut writer := (Gen.iso19111.json.Writer.new (α := α)) format
  let t'2 := Gen.iso19111.json.Writer.start_object (α := α) writer
  writer := t'2
  if ¬ (format.schema.isEmpty = true) then
    let t'4 := Gen.iso19111.json.Writer.key (α := α) writer "$schema"
    writer := t'4
    let t'6 := Gen.iso19111.json.Writer.string (α := α) writer format.schema
    writer := t'6
  let t'8 := Gen.iso19111.json.Writer.key (α := α) writer "type"
  writer := t'8
  let t'10 := Gen.iso19111.json.Writer.string (α := α) writer "Ellipsoid"
  writer := t'10
  let t'12 := Gen.iso19111.json.write_ellipsoid_members (α := α) writer self db ((Gen.iso19111.json.Place.top' (α := α)) ((Gen.iso19111.json.ident (α := α)) (Gen.iso19111.model.Ellipsoid.identifiers (α := α) self)))
  writer := t'12
  let t'14 := Gen.iso19111.json.Writer.end_object (α := α) writer
  writer := t'14
  return Gen.iso19111.json.Writer.finish (α := α) writer

@[nospecialize] def Gen.iso19111.model.BoundCRS.from_towgs84 {α : Type} [Num α] (source : (Gen.iso19111.model.Crs α)) (values : (Array α)) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.BoundCRS α)) := do
  let t'1 ← (Gen.iso19111.bound_import.bind_towgs84 (α := α)) source values
  match t'1 with
  | Gen.iso19111.model.Crs.Bound bound =>
    return bound
  | _ =>
    throw (Gen.iso19111.model.FactoryError.Invalid "TOWGS84 did not build a bound CRS")

@[nospecialize] def Gen.iso19111.model.CartesianCS.export_to_wkt {α : Type} [Num α] (self : (Gen.iso19111.model.CartesianCS α)) (formatter : (Gen.iso19111.wkt.WktFormatter α)) : (String × (Gen.iso19111.wkt.WktFormatter α)) := Id.run do
  let mut formatter := formatter
  let previous := formatter.output_axis
  formatter := ({ formatter with output_axis := Gen.iso19111.wkt.OutputAxisRule.Yes } : (Gen.iso19111.wkt.WktFormatter α))
  let t'2 := Gen.iso19111.wkt.export_cs (α := α) (Gen.iso19111.model.CoordinateSystem.Cartesian self) formatter
  formatter := t'2
  formatter := ({ formatter with output_axis := previous } : (Gen.iso19111.wkt.WktFormatter α))
  let t'3 := formatter.result
  formatter := ({ formatter with result := default } : (Gen.iso19111.wkt.WktFormatter α))
  return (t'3, formatter)

@[nospecialize] def Gen.iso19111.model.Conversion.convert_to_other_method {α : Type} [Num α] (self : (Gen.iso19111.model.Conversion α)) (method_code : Int) : (Option (Gen.iso19111.model.Conversion α)) := do
  let mut t'1 : (Gen.iso19111.model.GeodeticCRS α) := default
  let t'2 ← Gen.iso19111.model.Conversion.source_crs (α := α) self
  match t'2 with
  | Gen.iso19111.model.Crs.Geographic crs =>
    t'1 := Gen.iso19111.model.GeodeticCRS.Geographic crs
  | Gen.iso19111.model.Crs.Geodetic crs =>
    t'1 := crs
  | _ =>
    return (← none)
  let base := t'1
  (Gen.iso19111.convmethod.convert_to_other_method (α := α)) base self method_code

@[nospecialize] def Gen.iso19111.model.CoordinateSystem.export_to_json_with {α : Type} [Num α] (self : (Gen.iso19111.model.CoordinateSystem α)) (db : (Gen.iso19111.factory.DatabaseContext α)) (format : Gen.iso19111.json.JsonFormat) : (Except Gen.iso19111.model.FactoryError String) := do
  if True then
    let mut writer_c := (Gen.iso19111.json.Writer.new (α := α)) format
    let t'2 := Gen.iso19111.json.Writer.start_object (α := α) writer_c
    writer_c := t'2
    if ¬ (format.schema.isEmpty = true) then
      let t'4 := Gen.iso19111.json.Writer.key (α := α) writer_c "$schema"
      writer_c := t'4
      let t'6 := Gen.iso19111.json.Writer.string (α := α) writer_c format.schema
      writer_c := t'6
    let t'8 := Gen.iso19111.json.Writer.key (α := α) writer_c "type"
    writer_c := t'8
    let t'10 := Gen.iso19111.json.Writer.string (α := α) writer_c "CoordinateSystem"
    writer_c := t'10
    let t'12 := Gen.iso19111.json.Writer.key (α := α) writer_c "subtype"
    writer_c := t'12
    let t'14 := Gen.iso19111.json.Writer.string (α := α) writer_c (Gen.iso19111.model.CoordinateSystem.wkt2_type (α := α) self)
    writer_c := t'14
    let t'16 := Gen.iso19111.json.Writer.key (α := α) writer_c "axis"
    writer_c := t'16
    let t'18 := Gen.iso19111.json.Writer.start_array (α := α) writer_c
    writer_c := t'18
    for axis in Gen.iso19111.model.CoordinateSystem.axes (α := α) self do
      let t'20 := Gen.iso19111.json.write_axis (α := α) writer_c axis Gen.iso19111.json.Chain.Clear
      writer_c := t'20
    let t'22 := Gen.iso19111.json.Writer.end_array (α := α) writer_c
    writer_c := t'22
    let t'24 := Gen.iso19111.json.write_id (α := α) writer_c (Gen.iso19111.model.CoordinateSystem.identifiers (α := α) self) db
    writer_c := t'24
    let t'25 ← .ok ()
    let t'27 := Gen.iso19111.json.Writer.end_object (α := α) writer_c
    writer_c := t'27
    return Gen.iso19111.json.Writer.finish (α := α) writer_c
  else
    throw default

@[nospecialize] def Gen.iso19111.model.CoordinateSystem.export_to_wkt {α : Type} [Num α] (self : (Gen.iso19111.model.CoordinateSystem α)) (formatter : (Gen.iso19111.wkt.WktFormatter α)) : (String × (Gen.iso19111.wkt.WktFormatter α)) := Id.run do
  let mut formatter := formatter
  let previous := formatter.output_axis
  formatter := ({ formatter with output_axis := Gen.iso19111.wkt.OutputAxisRule.Yes } : (Gen.iso19111.wkt.WktFormatter α))
  if formatter.wkt2 = true then
    let t'2 := Gen.iso19111.wkt.export_cs (α := α) self formatter
    formatter := t'2
  formatter := ({ formatter with output_axis := previous } : (Gen.iso19111.wkt.WktFormatter α))
  let t'3 := formatter.result
  formatter := ({ formatter with result := default } : (Gen.iso19111.wkt.WktFormatter α))
  return (t'3, formatter)

@[nospecialize] def Gen.iso19111.model.Crs.normalize_for_visualization {α : Type} [Num α] (self : (Gen.iso19111.model.Crs α)) : (Gen.iso19111.model.Crs α) :=
  ((Gen.iso19111.normalize.normalized_crs (α := α)) self).getD self

@[nospecialize] def Gen.iso19111.model.DerivedConversion.convert_to_other_method {α : Type} [Num α] (self : (Gen.iso19111.model.DerivedConversion α)) (method_code : Int) : (Option (Gen.iso19111.model.Conversion α)) :=
  (Gen.iso19111.convmethod.convert_to_other_method (α := α)) (Gen.iso19111.model.DerivedConversion.source_crs (α := α) self) (Gen.iso19111.model.DerivedConversion.conversion' (α := α) self) method_code

@[nospecialize] def Gen.iso19111.model.Ellipsoid.export_to_wkt {α : Type} [Num α] (self : (Gen.iso19111.model.Ellipsoid α)) (formatter : (Gen.iso19111.wkt.WktFormatter α)) : (Except Gen.iso19111.model.FactoryError (String × (Gen.iso19111.wkt.WktFormatter α))) := do
  let mut formatter := formatter
  let t'2 := Gen.iso19111.wkt.export_ellipsoid (α := α) self formatter
  formatter := t'2
  let t'3 := formatter.result
  formatter := ({ formatter with result := default } : (Gen.iso19111.wkt.WktFormatter α))
  return (t'3, formatter)

@[nospecialize] def Gen.iso19111.model.Identifier.export_to_wkt {α : Type} [Num α] (self : Gen.iso19111.model.Identifier) (formatter : (Gen.iso19111.wkt.WktFormatter α)) : (Except Gen.iso19111.model.FactoryError (String × (Gen.iso19111.wkt.WktFormatter α))) := do
  let mut formatter := formatter
  if ¬ (formatter.wkt2 = true) then
    throw (Gen.iso19111.model.FactoryError.Format "an identifier with a citation or a URI can only be exported to WKT2")
  let t'2 := Gen.iso19111.wkt.WktFormatter.start_node (α := α) formatter "ID" Gen.iso19111.wkt.NodeId.Absent
  formatter := t'2
  let t'4 := Gen.iso19111.wkt.WktFormatter.add_quoted (α := α) formatter self.code_space
  formatter := t'4
  if ((Gen.iso19111.wkt.is_integer_code (α := α)) self.code) = true then
    let t'6 := Gen.iso19111.wkt.WktFormatter.add_raw (α := α) formatter self.code
    formatter := t'6
  else
    let t'8 := Gen.iso19111.wkt.WktFormatter.add_quoted (α := α) formatter self.code
    formatter := t'8
  match self.version with
  | some version =>
    if ((Gen.iso19111.wkt.is_number_token (α := α)) version) = true then
      let t'11 := Gen.iso19111.wkt.WktFormatter.add_raw (α := α) formatter version
      formatter := t'11
    else
      let t'13 := Gen.iso19111.wkt.WktFormatter.add_quoted (α := α) formatter version
      formatter := t'13
  | _ =>
    pure ()
  match self.authority_citation with
  | some title =>
    let t'17 := Gen.iso19111.wkt.WktFormatter.start_node (α := α) formatter "CITATION" Gen.iso19111.wkt.NodeId.Absent
    formatter := t'17
    let t'19 := Gen.iso19111.wkt.WktFormatter.add_quoted (α := α) formatter title
    formatter := t'19
    let t'21 := Gen.iso19111.wkt.WktFormatter.end_node (α := α) formatter
    formatter := t'21
  | _ =>
    pure ()
  match self.uri with
  | some uri =>
    let t'25 := Gen.iso19111.wkt.WktFormatter.start_node (α := α) formatter "URI" Gen.iso19111.wkt.NodeId.Absent
    formatter := t'25
    let t'27 := Gen.iso19111.wkt.WktFormatter.add_quoted (α := α) formatter uri
    formatter := t'27
    let t'29 := Gen.iso19111.wkt.WktFormatter.end_node (α := α) formatter
    formatter := t'29
  | _ =>
    pure ()
  let t'32 := Gen.iso19111.wkt.WktFormatter.end_node (α := α) formatter
  formatter := t'32
  let t'33 := formatter.result
  formatter := ({ formatter with result := default } : (Gen.iso19111.wkt.WktFormatter α))
  return (t'33, formatter)

@[nospecialize] def Gen.iso19111.model.PrimeMeridian.export_to_wkt {α : Type} [Num α] (self : (Gen.iso19111.model.PrimeMeridian α)) (formatter : (Gen.iso19111.wkt.WktFormatter α)) : (String × (Gen.iso19111.wkt.WktFormatter α)) := Id.run do
  let mut formatter := formatter
  let previous := formatter.omit_greenwich
  formatter := ({ formatter with omit_greenwich := false } : (Gen.iso19111.wkt.WktFormatter α))
  let t'2 := Gen.iso19111.wkt.export_prime_meridian (α := α) self formatter
  formatter := t'2
  formatter := ({ formatter with omit_greenwich := previous } : (Gen.iso19111.wkt.WktFormatter α))
  let t'3 := formatter.result
  formatter := ({ formatter with result := default } : (Gen.iso19111.wkt.WktFormatter α))
  return (t'3, formatter)

@[nospecialize] def Gen.iso19111.model.Transformation.create_abridged_molodensky {α : Type} [Num α] (props : Gen.iso19111.buildop.OpProps) (source : (Gen.iso19111.model.Crs α)) (target : (Gen.iso19111.model.Crs α)) (shifts : (Array α)) (accuracy : (Option α)) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.Transformation α)) :=
  (Gen.iso19111.buildop.transformations.molodensky (α := α)) props source target (9605 : Int) shifts accuracy

@[nospecialize] def Gen.iso19111.model.Transformation.create_coordinate_frame_rotation {α : Type} [Num α] (props : Gen.iso19111.buildop.OpProps) (source : (Gen.iso19111.model.Crs α)) (target : (Gen.iso19111.model.Crs α)) (helmert : (Array α)) (accuracy : (Option α)) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.Transformation α)) := do
  let t'1 ← (Gen.iso19111.buildop.transformations.HelmertDomain.of (α := α)) source target
  let code := Gen.iso19111.buildop.transformations.HelmertDomain.pick (α := α) t'1 (1032 : Int) (9607 : Int) (1038 : Int)
  let values := (Gen.iso19111.buildop.transformations.helmert_values (α := α)) #[Rs.idx helmert (0 : Int), Rs.idx helmert (1 : Int), Rs.idx helmert (2 : Int)] #[Rs.idx helmert (3 : Int), Rs.idx helmert (4 : Int), Rs.idx helmert (5 : Int)] (Rs.idx helmert (6 : Int))
  (Gen.iso19111.buildop.transformations.build (α := α)) props source target code values accuracy

@[nospecialize] def Gen.iso19111.model.Transformation.create_geocentric_translations {α : Type} [Num α] (props : Gen.iso19111.buildop.OpProps) (source : (Gen.iso19111.model.Crs α)) (target : (Gen.iso19111.model.Crs α)) (x : α) (y : α) (z : α) (accuracy : (Option α)) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.Transformation α)) := do
  let t'1 ← (Gen.iso19111.buildop.transformations.HelmertDomain.of (α := α)) source target
  let code := Gen.iso19111.buildop.transformations.HelmertDomain.pick (α := α) t'1 (1031 : Int) (9603 : Int) (1035 : Int)
  let values := #[(Gen.iso19111.model.ParameterValue.length (α := α)) x, (Gen.iso19111.model.ParameterValue.length (α := α)) y, (Gen.iso19111.model.ParameterValue.length (α := α)) z]
  (Gen.iso19111.buildop.transformations.build (α := α)) props source target code values accuracy

@[nospecialize] def Gen.iso19111.model.Transformation.create_geographic_2d_offsets {α : Type} [Num α] (props : Gen.iso19111.buildop.OpProps) (source : (Gen.iso19111.model.Crs α)) (target : (Gen.iso19111.model.Crs α)) (latitude : α) (longitude : α) (accuracy : (Option α)) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.Transformation α)) :=
  (Gen.iso19111.buildop.transformations.build (α := α)) props source target (9619 : Int) #[(Gen.iso19111.model.ParameterValue.angle (α := α)) latitude, (Gen.iso19111.model.ParameterValue.angle (α := α)) longitude] accuracy

@[nospecialize] def Gen.iso19111.model.Transformation.create_geographic_2d_with_height_offsets {α : Type} [Num α] (props : Gen.iso19111.buildop.OpProps) (source : (Gen.iso19111.model.Crs α)) (target : (Gen.iso19111.model.Crs α)) (latitude : α) (longitude : α) (height : α) (accuracy : (Option α)) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.Transformation α)) :=
  (Gen.iso19111.buildop.transformations.build (α := α)) props source target (9618 : Int) #[(Gen.iso19111.model.ParameterValue.angle (α := α)) latitude, (Gen.iso19111.model.ParameterValue.angle (α := α)) longitude, (Gen.iso19111.model.ParameterValue.length (α := α)) height] accuracy

@[nospecialize] def Gen.iso19111.model.Transformation.create_geographic_3d_offsets {α : Type} [Num α] (props : Gen.iso19111.buildop.OpProps) (source : (Gen.iso19111.model.Crs α)) (target : (Gen.iso19111.model.Crs α)) (latitude : α) (longitude : α) (height : α) (accuracy : (Option α)) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.Transformation α)) :=
  (Gen.iso19111.buildop.transformations.build (α := α)) props source target (9660 : Int) #[(Gen.iso19111.model.ParameterValue.angle (α := α)) latitude, (Gen.iso19111.model.ParameterValue.angle (α := α)) longitude, (Gen.iso19111.model.ParameterValue.length (α := α)) height] accuracy

@[nospecialize] def Gen.iso19111.model.Transformation.create_longitude_rotation {α : Type} [Num α] (props : Gen.iso19111.buildop.OpProps) (source : (Gen.iso19111.model.Crs α)) (target : (Gen.iso19111.model.Crs α)) (offset : α) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.Transformation α)) :=
  (Gen.iso19111.buildop.transformations.build (α := α)) props source target (9601 : Int) #[(Gen.iso19111.model.ParameterValue.angle (α := α)) offset] none

@[nospecialize] def Gen.iso19111.model.Transformation.create_molodensky {α : Type} [Num α] (props : Gen.iso19111.buildop.OpProps) (source : (Gen.iso19111.model.Crs α)) (target : (Gen.iso19111.model.Crs α)) (shifts : (Array α)) (accuracy : (Option α)) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.Transformation α)) :=
  (Gen.iso19111.buildop.transformations.molodensky (α := α)) props source target (9604 : Int) shifts accuracy

@[nospecialize] def Gen.iso19111.model.Transformation.create_ntv2 {α : Type} [Num α] (props : Gen.iso19111.buildop.OpProps) (source : (Gen.iso19111.model.Crs α)) (target : (Gen.iso19111.model.Crs α)) (filename : String) (accuracy : (Option α)) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.Transformation α)) :=
  (Gen.iso19111.buildop.transformations.build (α := α)) props source target (9615 : Int) #[(Gen.iso19111.model.ParameterValue.filename (α := α)) filename] accuracy

@[nospecialize] def Gen.iso19111.model.Transformation.create_position_vector {α : Type} [Num α] (props : Gen.iso19111.buildop.OpProps) (source : (Gen.iso19111.model.Crs α)) (target : (Gen.iso19111.model.Crs α)) (helmert : (Array α)) (accuracy : (Option α)) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.Transformation α)) := do
  let t'1 ← (Gen.iso19111.buildop.transformations.HelmertDomain.of (α := α)) source target
  let code := Gen.iso19111.buildop.transformations.HelmertDomain.pick (α := α) t'1 (1033 : Int) (9606 : Int) (1037 : Int)
  let values := (Gen.iso19111.buildop.transformations.helmert_values (α := α)) #[Rs.idx helmert (0 : Int), Rs.idx helmert (1 : Int), Rs.idx helmert (2 : Int)] #[Rs.idx helmert (3 : Int), Rs.idx helmert (4 : Int), Rs.idx helmert (5 : Int)] (Rs.idx helmert (6 : Int))
  (Gen.iso19111.buildop.transformations.build (α := α)) props source target code values accuracy

@[nospecialize] def Gen.iso19111.model.Transformation.create_time_dependent_coordinate_frame_rotation {α : Type} [Num α] (props : Gen.iso19111.buildop.OpProps) (source : (Gen.iso19111.model.Crs α)) (target : (Gen.iso19111.model.Crs α)) (helmert : (Array α)) (rates : (Array α)) (epoch : α) (accuracy : (Option α)) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.Transformation α)) := do
  let t'1 ← (Gen.iso19111.buildop.transformations.HelmertDomain.of (α := α)) source target
  let code := Gen.iso19111.buildop.transformations.HelmertDomain.pick (α := α) t'1 (1056 : Int) (1057 : Int) (1058 : Int)
  let values := (Gen.iso19111.buildop.transformations.time_dependent_values (α := α)) helmert rates epoch
  (Gen.iso19111.buildop.transformations.build (α := α)) props source target code values accuracy

@[nospecialize] def Gen.iso19111.model.Transformation.create_time_dependent_position_vector {α : Type} [Num α] (props : Gen.iso19111.buildop.OpProps) (source : (Gen.iso19111.model.Crs α)) (target : (Gen.iso19111.model.Crs α)) (helmert : (Array α)) (rates : (Array α)) (epoch : α) (accuracy : (Option α)) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.Transformation α)) := do
  let t'1 ← (Gen.iso19111.buildop.transformations.HelmertDomain.of (α := α)) source target
  let code := Gen.iso19111.buildop.transformations.HelmertDomain.pick (α := α) t'1 (1053 : Int) (1054 : Int) (1055 : Int)
  let values := (Gen.iso19111.buildop.transformations.time_dependent_values (α := α)) helmert rates epoch
  (Gen.iso19111.buildop.transformations.build (α := α)) props source target code values accuracy

@[nospecialize] def Gen.iso19111.model.Transformation.create_towgs84 {α : Type} [Num α] (source : (Gen.iso19111.model.Crs α)) (values : (Array α)) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.Transformation α)) := do
  if ((Int.ofNat values.size) ≠ (3 : Int)) ∧ ((Int.ofNat values.size) ≠ (7 : Int)) then
    throw (Gen.iso19111.model.FactoryError.Invalid "Invalid number of elements in TOWGS84Parameters")
  let some geodetic := (Gen.iso19111.buildop.transformations.towgs84_geodetic (α := α)) source
    | throw (Gen.iso19111.model.FactoryError.Invalid "Cannot find GeodeticCRS in sourceCRS of TOWGS84 transformation")
  let target := match geodetic with | Gen.iso19111.model.Crs.Geodetic (Gen.iso19111.model.GeodeticCRS.Geocentric _) => Gen.iso19111.model.Crs.Geodetic (Gen.iso19111.model.GeodeticCRS.epsg_4978 (α := α)) | _ => Gen.iso19111.model.Crs.Geographic (Gen.iso19111.model.GeographicCRS.epsg_4326 (α := α))
  let props := Gen.iso19111.buildop.OpProps.name' (α := α) (Gen.iso19111.buildop.OpProps.new (α := α)) ("Transformation from " ++ (Gen.iso19111.model.Crs.name (α := α) source) ++ " to WGS84")
  if (Int.ofNat values.size) = (3 : Int) then
    (Gen.iso19111.model.Transformation.create_geocentric_translations (α := α)) props geodetic target (Rs.idx values (0 : Int)) (Rs.idx values (1 : Int)) (Rs.idx values (2 : Int)) none
  else
    let mut helmert := Array.replicate (Int.toNat (7 : Int)) (0.0 : α)
    helmert := values
    (Gen.iso19111.model.Transformation.create_position_vector (α := α)) props geodetic target helmert none

@[nospecialize] def Gen.iso19111.model.Transformation.create_vertcon {α : Type} [Num α] (props : Gen.iso19111.buildop.OpProps) (source : (Gen.iso19111.model.Crs α)) (target : (Gen.iso19111.model.Crs α)) (filename : String) (accuracy : (Option α)) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.Transformation α)) :=
  (Gen.iso19111.buildop.transformations.build (α := α)) props source target (9658 : Int) #[(Gen.iso19111.model.ParameterValue.filename (α := α)) filename] accuracy

@[nospecialize] def Gen.iso19111.model.Transformation.create_vertical_offset {α : Type} [Num α] (props : Gen.iso19111.buildop.OpProps) (source : (Gen.iso19111.model.Crs α)) (target : (Gen.iso19111.model.Crs α)) (offset : α) (accuracy : (Option α)) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.Transformation α)) :=
  (Gen.iso19111.buildop.transformations.build (α := α)) props source target (9616 : Int) #[(Gen.iso19111.model.ParameterValue.length (α := α)) offset] accuracy

end ProjModel
