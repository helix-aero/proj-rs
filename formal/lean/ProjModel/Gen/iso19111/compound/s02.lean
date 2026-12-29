-- Written by formal/extract from src/iso19111/compound.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.iso19111.compound.s00
import ProjModel.Gen.iso19111.model.s00
import ProjModel.Gen.iso19111.model.s01

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.iso19111.compound.cgvd_transition {α : Type} [Num α] (vertical : (Gen.iso19111.model.VerticalCRS α)) (other : (Gen.iso19111.model.VerticalCRS α)) : Bool :=
  (let grid := Option.map (Gen.iso19111.model.GeoidModel.name' (α := α)) (Rs.getO (Gen.iso19111.model.VerticalCRS.geoid_models' (α := α) vertical) 0); let to_2013a := fun (year : String) => (decide ((Gen.iso19111.model.VerticalCRS.name (α := α) other) = ("CGVD2013a(" ++ year ++ ") height"))) && (Gen.iso19111.model.VerticalCRS.geoid_models' (α := α) other).isEmpty; (decide ((Gen.iso19111.model.VerticalCRS.name (α := α) vertical) = "CGVD28 height")) && (match grid with | some "HT2_1997" => to_2013a "1997" | some "HT2_2002" => to_2013a "2002" | some "HT2_2010" => to_2013a "2010" | _ => false))

@[nospecialize] def Gen.iso19111.compound.get_step_count {α : Type} [Num α] (operation : (Gen.iso19111.model.CoordinateOperation α)) : Int :=
  match operation with | Gen.iso19111.model.CoordinateOperation.Concatenated concatenated => Int.ofNat concatenated.steps.size | _ => (1 : Int)

@[nospecialize] def Gen.iso19111.compound.is_null_offset {α : Type} [Num α] (operation : (Gen.iso19111.model.CoordinateOperation α)) : Bool :=
  (Rs.startsWith (Gen.iso19111.model.CoordinateOperation.name (α := α) operation) (Rs.pStr (Gen.iso19111.compound.NULL_GEOGRAPHIC_OFFSET (α := α) : String))) && (!(Rs.contains (Gen.iso19111.model.CoordinateOperation.name (α := α) operation) (Rs.pStr " + ")))

@[nospecialize] def Gen.iso19111.compound.accuracy_sum {α : Type} [Num α] (operations : (Array (Gen.iso19111.model.CoordinateOperation α))) : (Option α) :=
  Option.map (fun x => Rs.sumF x) (Rs.sequenceO (operations.map (fun (operation : (Gen.iso19111.model.CoordinateOperation α)) => match operation with | Gen.iso19111.model.CoordinateOperation.Conversion _ => some (0.0 : α) | other => Gen.iso19111.model.CoordinateOperation.accuracy (α := α) other)))

@[nospecialize] def Gen.iso19111.compound.get_remarks {α : Type} [Num α] (operations : (Array (Gen.iso19111.model.CoordinateOperation α))) : String := Id.run do
  let mut remarks : String := ""
  for operation in operations do
    let own := Gen.iso19111.model.CoordinateOperation.remarks (α := α) operation
    if own.isEmpty = true then
      continue
    if ¬ (remarks.isEmpty = true) then
      remarks := remarks.push '\n'
    let name := Gen.iso19111.model.CoordinateOperation.name (α := α) operation
    remarks := remarks ++ "For "
    remarks := remarks ++ ((Rs.stripPrefix name (Rs.pStr "Inverse of ")).getD name)
    match Rs.getO (Gen.iso19111.model.CoordinateOperation.identifiers (α := α) operation) 0 with
    | some identifier =>
      let mut authority := Gen.iso19111.model.Identifier.code_space' (α := α) identifier
      match (Rs.stripPrefix authority (Rs.pStr "INVERSE(")).bind (fun (text : String) => Rs.stripSuffix text (Rs.pChar ')')) with
      | some inner =>
        authority := inner
      | _ =>
        pure ()
      match (Rs.stripPrefix authority (Rs.pStr "DERIVED_FROM(")).bind (fun (text : String) => Rs.stripSuffix text (Rs.pChar ')')) with
      | some inner =>
        authority := inner
      | _ =>
        pure ()
      remarks := remarks ++ (" (" ++ authority ++ ":" ++ (Gen.iso19111.model.Identifier.code' (α := α) identifier) ++ ")")
    | _ =>
      pure ()
    remarks := remarks ++ ": "
    remarks := remarks ++ own
  return remarks

@[nospecialize] def Gen.iso19111.compound.with_remarks {α : Type} [Num α] (operation : (Gen.iso19111.model.CoordinateOperation α)) (operations : (Array (Gen.iso19111.model.CoordinateOperation α))) : (Gen.iso19111.model.CoordinateOperation α) := Id.run do
  let mut operation := operation
  match operation with
  | Gen.iso19111.model.CoordinateOperation.Concatenated concatenated =>
    let mut concatenated := concatenated
    concatenated := ({ concatenated with identified := ({ concatenated.identified with remarks := (Gen.iso19111.compound.get_remarks (α := α)) operations } : (Gen.iso19111.model.Identified α)) } : (Gen.iso19111.model.ConcatenatedOperation α))
    operation := Gen.iso19111.model.CoordinateOperation.Concatenated concatenated
  | _ =>
    pure ()
  return operation

@[nospecialize] def Gen.iso19111.compound.is_ballpark_vertical {α : Type} [Num α] (operation : (Gen.iso19111.model.CoordinateOperation α)) : Bool :=
  Rs.contains (Gen.iso19111.model.CoordinateOperation.name (α := α) operation) (Rs.pStr (Gen.iso19111.compound.BALLPARK_VERTICAL_TRANSFORMATION (α := α) : String))

set_option genInjectivity false in
set_option genSizeOf false in
structure Gen.iso19111.compound.set_crss_update_inverse.Cycle (α : Type) [Num α] where
  iso19111_compound_set_crss_update_inverse : ∀ (operation : (Gen.iso19111.model.CoordinateOperation α)) (source : (Gen.iso19111.model.Crs α)) (target : (Gen.iso19111.model.Crs α)), (Gen.iso19111.model.CoordinateOperation α)
  iso19111_compound_update_step_end : ∀ (step : (Gen.iso19111.model.ConcatenatedStep α)) (end' : Gen.iso19111.compound.EndOfStep) (crs : (Gen.iso19111.model.Crs α)), (Gen.iso19111.model.ConcatenatedStep α)

@[nospecialize] def Gen.iso19111.compound.set_crss_update_inverse.once {α : Type} [Num α] (rec' : Unit → Gen.iso19111.compound.set_crss_update_inverse.Cycle α) (operation : (Gen.iso19111.model.CoordinateOperation α)) (source : (Gen.iso19111.model.Crs α)) (target : (Gen.iso19111.model.Crs α)) : (Gen.iso19111.model.CoordinateOperation α) := Id.run do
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
    let t'7 := (0 : Int)
    if 0 ≤ t'7 ∧ t'7 < Int.ofNat concatenated.steps.size then
      let t'10 := t'7
      let t'12 := (rec' ()).iso19111_compound_update_step_end (Rs.idx concatenated.steps t'10) Gen.iso19111.compound.EndOfStep.Source source'1
      concatenated := ({ concatenated with steps := Rs.setIdx concatenated.steps t'10 t'12 } : (Gen.iso19111.model.ConcatenatedOperation α))
      operation := Gen.iso19111.model.CoordinateOperation.Concatenated concatenated
    let t'14 := Int.ofNat concatenated.steps.size - 1
    if 0 ≤ t'14 ∧ t'14 < Int.ofNat concatenated.steps.size then
      let t'17 := t'14
      let t'19 := (rec' ()).iso19111_compound_update_step_end (Rs.idx concatenated.steps t'17) Gen.iso19111.compound.EndOfStep.Target target'2
      concatenated := ({ concatenated with steps := Rs.setIdx concatenated.steps t'17 t'19 } : (Gen.iso19111.model.ConcatenatedOperation α))
      operation := Gen.iso19111.model.CoordinateOperation.Concatenated concatenated
  return operation

@[nospecialize] def Gen.iso19111.compound.update_step_end.once {α : Type} [Num α] (rec' : Unit → Gen.iso19111.compound.set_crss_update_inverse.Cycle α) (step : (Gen.iso19111.model.ConcatenatedStep α)) (end' : Gen.iso19111.compound.EndOfStep) (crs : (Gen.iso19111.model.Crs α)) : (Gen.iso19111.model.ConcatenatedStep α) := Id.run do
  let mut step := step
  let stored_source := Gen.iso19111.model.CoordinateOperation.source_shared (α := α) step.operation
  let stored_target := Gen.iso19111.model.CoordinateOperation.target_shared (α := α) step.operation
  let (running_source, running_target) := if step.reverse = true then (stored_target, stored_source) else (stored_source, stored_target)
  let (new_source, new_target) := match end' with | Gen.iso19111.compound.EndOfStep.Source => (some crs, running_target) | Gen.iso19111.compound.EndOfStep.Target => (running_source, some crs)
  let (some new_source'1, some new_target'2) := (new_source, new_target)
    | return step
  if step.reverse = true then
    let t'4 := (rec' ()).iso19111_compound_set_crss_update_inverse step.operation new_target'2 new_source'1
    step := ({ step with operation := t'4 } : (Gen.iso19111.model.ConcatenatedStep α))
  else
    let t'6 := (rec' ()).iso19111_compound_set_crss_update_inverse step.operation new_source'1 new_target'2
    step := ({ step with operation := t'6 } : (Gen.iso19111.model.ConcatenatedStep α))
  return step

@[nospecialize] def Gen.iso19111.compound.set_crss_update_inverse.deep {α : Type} [Num α] (n : Nat) : Unit → Gen.iso19111.compound.set_crss_update_inverse.Cycle α :=
  match n with
  | 0 => fun _ => {
      iso19111_compound_set_crss_update_inverse := fun operation source target => default
      iso19111_compound_update_step_end := fun step end' crs => default
    }
  | n + 1 => fun _ => {
      iso19111_compound_set_crss_update_inverse := fun operation source target => Gen.iso19111.compound.set_crss_update_inverse.once (α := α) (Gen.iso19111.compound.set_crss_update_inverse.deep (α := α) n) operation source target
      iso19111_compound_update_step_end := fun step end' crs => Gen.iso19111.compound.update_step_end.once (α := α) (Gen.iso19111.compound.set_crss_update_inverse.deep (α := α) n) step end' crs
    }

@[nospecialize] def Gen.iso19111.compound.set_crss_update_inverse {α : Type} [Num α] (operation : (Gen.iso19111.model.CoordinateOperation α)) (source : (Gen.iso19111.model.Crs α)) (target : (Gen.iso19111.model.Crs α)) : (Gen.iso19111.model.CoordinateOperation α) :=
  Gen.iso19111.compound.set_crss_update_inverse.once (α := α) (Gen.iso19111.compound.set_crss_update_inverse.deep (α := α) Rs.loopFuel) operation source target

@[nospecialize] def Gen.iso19111.compound.update_step_end {α : Type} [Num α] (step : (Gen.iso19111.model.ConcatenatedStep α)) (end' : Gen.iso19111.compound.EndOfStep) (crs : (Gen.iso19111.model.Crs α)) : (Gen.iso19111.model.ConcatenatedStep α) :=
  Gen.iso19111.compound.update_step_end.once (α := α) (Gen.iso19111.compound.set_crss_update_inverse.deep (α := α) Rs.loopFuel) step end' crs

@[nospecialize] def Gen.iso19111.compound.with_endpoints {α : Type} [Num α] (operation : (Gen.iso19111.model.CoordinateOperation α)) (source : (Gen.iso19111.model.Crs α)) (target : (Gen.iso19111.model.Crs α)) : (Gen.iso19111.model.CoordinateOperation α) := Id.run do
  let mut operation := operation
  let t'2 := Gen.iso19111.compound.set_crss_update_inverse (α := α) operation source target
  operation := t'2
  return operation

@[nospecialize] def Gen.iso19111.compound.is_same_datum_unit_change {α : Type} [Num α] (transformation : (Gen.iso19111.model.Transformation α)) : Bool :=
  (decide ((Gen.iso19111.model.OperationMethod.code' (α := α) (Gen.iso19111.model.Transformation.method' (α := α) transformation)) = "1069")) && (!(Rs.contains (Rs.lower (Gen.iso19111.model.Transformation.name (α := α) transformation)) (Rs.pStr "ballpark")))

@[nospecialize] def Gen.iso19111.compound.flat_operations.once {α : Type} [Num α] (rec' : ∀ (operation : (Gen.iso19111.model.CoordinateOperation α)), (Array (Gen.iso19111.model.CoordinateOperation α))) (operation : (Gen.iso19111.model.CoordinateOperation α)) : (Array (Gen.iso19111.model.CoordinateOperation α)) :=
  match operation with | Gen.iso19111.model.CoordinateOperation.Concatenated concatenated => (Gen.iso19111.model.ConcatenatedOperation.steps' (α := α) concatenated).flatMap (fun (step : (Gen.iso19111.model.ConcatenatedStep α)) => (rec') (Gen.iso19111.model.ConcatenatedStep.operation' (α := α) step)) | other => #[other]

@[nospecialize] def Gen.iso19111.compound.flat_operations.deep {α : Type} [Num α] (n : Nat) : ∀ (operation : (Gen.iso19111.model.CoordinateOperation α)), (Array (Gen.iso19111.model.CoordinateOperation α)) :=
  match n with
  | 0 => fun operation => default
  | n + 1 => fun operation => Gen.iso19111.compound.flat_operations.once (α := α) (Gen.iso19111.compound.flat_operations.deep (α := α) n) operation

@[nospecialize] def Gen.iso19111.compound.flat_operations {α : Type} [Num α] (operation : (Gen.iso19111.model.CoordinateOperation α)) : (Array (Gen.iso19111.model.CoordinateOperation α)) :=
  Gen.iso19111.compound.flat_operations.once (α := α) (Gen.iso19111.compound.flat_operations.deep (α := α) Rs.loopFuel) operation

@[nospecialize] def Gen.iso19111.compound.is_transformation_step {α : Type} [Num α] (operation : (Gen.iso19111.model.CoordinateOperation α)) : Bool :=
  match operation with | Gen.iso19111.model.CoordinateOperation.Transformation transformation => (if (((Gen.iso19111.model.OperationMethod.code' (α := α) (Gen.iso19111.model.Transformation.method' (α := α) transformation)) ≠ "9602") ∧ (¬ ((Gen.iso19111.model.Transformation.is_point_motion (α := α) transformation) = true))) then true else (match operation with | _ => false)) | _ => (match operation with | _ => false)

@[nospecialize] def Gen.iso19111.compound.has_identifiers.once {α : Type} [Num α] (rec' : ∀ (operation : (Gen.iso19111.model.CoordinateOperation α)), Bool) (operation : (Gen.iso19111.model.CoordinateOperation α)) : Bool := Id.run do
  if ¬ ((Gen.iso19111.model.CoordinateOperation.identifiers (α := α) operation).isEmpty = true) then
    return true
  match operation with
  | Gen.iso19111.model.CoordinateOperation.Concatenated concatenated =>
    return (Gen.iso19111.model.ConcatenatedOperation.steps' (α := α) concatenated).any (fun (step : (Gen.iso19111.model.ConcatenatedStep α)) => (rec') (Gen.iso19111.model.ConcatenatedStep.operation' (α := α) step))
  | _ =>
    return false

@[nospecialize] def Gen.iso19111.compound.has_identifiers.deep {α : Type} [Num α] (n : Nat) : ∀ (operation : (Gen.iso19111.model.CoordinateOperation α)), Bool :=
  match n with
  | 0 => fun operation => default
  | n + 1 => fun operation => Gen.iso19111.compound.has_identifiers.once (α := α) (Gen.iso19111.compound.has_identifiers.deep (α := α) n) operation

@[nospecialize] def Gen.iso19111.compound.has_identifiers {α : Type} [Num α] (operation : (Gen.iso19111.model.CoordinateOperation α)) : Bool :=
  Gen.iso19111.compound.has_identifiers.once (α := α) (Gen.iso19111.compound.has_identifiers.deep (α := α) Rs.loopFuel) operation

@[nospecialize] def Gen.iso19111.compound.geographic_datum_name {α : Type} [Num α] (geog : (Gen.iso19111.model.GeographicCRS α)) : (Option String) :=
  (Option.map (fun (datum : (Gen.iso19111.model.GeodeticReferenceFrame α)) => Gen.iso19111.model.GeodeticReferenceFrame.name (α := α) datum) (Gen.iso19111.model.GeographicCRS.datum' (α := α) geog)).or (Option.map (fun (ensemble : (Gen.iso19111.model.DatumEnsemble α)) => Gen.iso19111.model.DatumEnsemble.name (α := α) ensemble) (Gen.iso19111.model.GeographicCRS.datum_ensemble (α := α) geog))

@[nospecialize] def Gen.iso19111.compound.is_synthesized_ballpark {α : Type} [Num α] (operation : (Gen.iso19111.model.CoordinateOperation α)) : Bool :=
  Rs.contains (Gen.iso19111.model.CoordinateOperation.name (α := α) operation) (Rs.pStr "(ballpark vertical transformation, without ellipsoid height to vertical height correction)")

@[nospecialize] def Gen.iso19111.compound.vertical_datum_name {α : Type} [Num α] (vertical : (Gen.iso19111.model.VerticalCRS α)) : (Option String) :=
  (Option.map (fun (datum : (Gen.iso19111.model.VerticalReferenceFrame α)) => Gen.iso19111.model.VerticalReferenceFrame.name (α := α) datum) (Gen.iso19111.model.VerticalCRS.datum' (α := α) vertical)).or (Option.map (fun (ensemble : (Gen.iso19111.model.DatumEnsemble α)) => Gen.iso19111.model.DatumEnsemble.name (α := α) ensemble) (Gen.iso19111.model.VerticalCRS.datum_ensemble (α := α) vertical))

@[nospecialize] def Gen.iso19111.compound.horizontal_axes_reversed {α : Type} [Num α] (src : (Gen.iso19111.model.GeographicCRS α)) (dst : (Gen.iso19111.model.GeographicCRS α)) : Bool := Id.run do
  let first := fun (geographic : (Gen.iso19111.model.GeographicCRS α)) => Option.map (fun (axis : (Gen.iso19111.model.Axis α)) => Rs.lower (Gen.iso19111.model.Axis.direction' (α := α) axis)) (Rs.getO (Gen.iso19111.model.EllipsoidalCS.axes' (α := α) (Gen.iso19111.model.GeographicCRS.coordinate_system' (α := α) geographic)) 0)
  let (some src'1, some dst'2) := (first src, first dst)
    | return false
  let latitude := fun (direction : String) => (decide (direction = "north")) || (decide (direction = "south"))
  let longitude := fun (direction : String) => (decide (direction = "east")) || (decide (direction = "west"))
  return ((latitude src'1) && (longitude dst'2)) || ((longitude src'1) && (latitude dst'2))

@[nospecialize] def Gen.iso19111.compound.vertical_si {α : Type} [Num α] (geographic : (Gen.iso19111.model.GeographicCRS α)) : α :=
  (Option.map (fun (axis : (Gen.iso19111.model.Axis α)) => Gen.iso19111.model.UnitOfMeasure.conversion_to_si (α := α) (Gen.iso19111.model.Axis.unit' (α := α) axis)) (Rs.getO (Gen.iso19111.model.EllipsoidalCS.axes' (α := α) (Gen.iso19111.model.GeographicCRS.coordinate_system' (α := α) geographic)) (2 : Int))).getD (1.0 : α)

@[nospecialize] def Gen.iso19111.compound.vertical_metre_crs {α : Type} [Num α] (vertical : (Gen.iso19111.model.VerticalCRS α)) : (Gen.iso19111.model.VerticalCRS α) :=
  ({ identified := (Gen.iso19111.model.Identified.named (α := α)) ((Gen.iso19111.compound.vertical_metre_name (α := α)) (Gen.iso19111.model.VerticalCRS.name (α := α) vertical)), datum := vertical.datum, ensemble := vertical.ensemble, coordinate_system := (Gen.iso19111.model.VerticalCS.create_gravity_related_height (α := α)) (Gen.iso19111.model.UnitOfMeasure.metre (α := α)), geoid_models := #[] } : (Gen.iso19111.model.VerticalCRS α))

end ProjModel
