-- Written by formal/extract from src/iso19111/bound_ops.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.iso19111.model.s01

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.iso19111.bound_ops.operation_source {α : Type} [Num α] (operation : (Gen.iso19111.model.CoordinateOperation α)) : (Option (Gen.iso19111.model.Crs α)) :=
  match operation with | Gen.iso19111.model.CoordinateOperation.Conversion conversion => Gen.iso19111.model.Conversion.source_crs (α := α) conversion | Gen.iso19111.model.CoordinateOperation.Transformation transformation => Gen.iso19111.model.Transformation.source_crs (α := α) transformation | Gen.iso19111.model.CoordinateOperation.Concatenated concatenated => Gen.iso19111.model.ConcatenatedOperation.source_crs (α := α) concatenated

@[nospecialize] def Gen.iso19111.bound_ops.operation_target {α : Type} [Num α] (operation : (Gen.iso19111.model.CoordinateOperation α)) : (Option (Gen.iso19111.model.Crs α)) :=
  match operation with | Gen.iso19111.model.CoordinateOperation.Conversion conversion => Gen.iso19111.model.Conversion.target_crs (α := α) conversion | Gen.iso19111.model.CoordinateOperation.Transformation transformation => Gen.iso19111.model.Transformation.target_crs (α := α) transformation | Gen.iso19111.model.CoordinateOperation.Concatenated concatenated => Gen.iso19111.model.ConcatenatedOperation.target_crs (α := α) concatenated

@[nospecialize] def Gen.iso19111.bound_ops.extract_geodetic {α : Type} [Num α] (crs : (Gen.iso19111.model.Crs α)) : (Option (Gen.iso19111.model.Crs α)) :=
  match crs with | Gen.iso19111.model.Crs.Geographic _ | Gen.iso19111.model.Crs.Geodetic _ => some crs | Gen.iso19111.model.Crs.Projected projected => some (Gen.iso19111.model.Crs.Geodetic (Gen.iso19111.model.ProjectedCRS.base_crs (α := α) projected)) | _ => none

@[nospecialize] def Gen.iso19111.bound_ops.set_endpoints {α : Type} [Num α] (operation : (Gen.iso19111.model.CoordinateOperation α)) (source : (Gen.iso19111.model.Crs α)) (target : (Gen.iso19111.model.Crs α)) : (Gen.iso19111.model.CoordinateOperation α) := Id.run do
  let mut operation := operation
  match operation with
  | Gen.iso19111.model.CoordinateOperation.Conversion conversion =>
    let mut conversion := conversion
    conversion := ({ conversion with source := some (Gen.iso19111.model.Crs.share (α := α) source) } : (Gen.iso19111.model.Conversion α))
    operation := Gen.iso19111.model.CoordinateOperation.Conversion conversion
    conversion := ({ conversion with target := some (Gen.iso19111.model.Crs.share (α := α) target) } : (Gen.iso19111.model.Conversion α))
    operation := Gen.iso19111.model.CoordinateOperation.Conversion conversion
  | Gen.iso19111.model.CoordinateOperation.Transformation transformation =>
    let mut transformation := transformation
    transformation := ({ transformation with source := some (Gen.iso19111.model.Crs.share (α := α) source) } : (Gen.iso19111.model.Transformation α))
    operation := Gen.iso19111.model.CoordinateOperation.Transformation transformation
    transformation := ({ transformation with target := some (Gen.iso19111.model.Crs.share (α := α) target) } : (Gen.iso19111.model.Transformation α))
    operation := Gen.iso19111.model.CoordinateOperation.Transformation transformation
  | Gen.iso19111.model.CoordinateOperation.Concatenated concatenated =>
    let mut concatenated := concatenated
    concatenated := ({ concatenated with source := some (Gen.iso19111.model.Crs.share (α := α) source) } : (Gen.iso19111.model.ConcatenatedOperation α))
    operation := Gen.iso19111.model.CoordinateOperation.Concatenated concatenated
    concatenated := ({ concatenated with target := some (Gen.iso19111.model.Crs.share (α := α) target) } : (Gen.iso19111.model.ConcatenatedOperation α))
    operation := Gen.iso19111.model.CoordinateOperation.Concatenated concatenated
  return operation

@[nospecialize] def Gen.iso19111.bound_ops.single_axis_count {α : Type} [Num α] (crs : (Gen.iso19111.model.Crs α)) : (Option Int) :=
  match crs with | Gen.iso19111.model.Crs.Geographic geographic | Gen.iso19111.model.Crs.Geodetic (Gen.iso19111.model.GeodeticCRS.Geographic geographic) => some (Int.ofNat (Gen.iso19111.model.EllipsoidalCS.axes' (α := α) (Gen.iso19111.model.GeographicCRS.coordinate_system' (α := α) geographic)).size) | Gen.iso19111.model.Crs.Geodetic (Gen.iso19111.model.GeodeticCRS.Geocentric _) => some (3 : Int) | Gen.iso19111.model.Crs.Projected projected => some (Int.ofNat (Gen.iso19111.model.CartesianCS.axes' (α := α) (Gen.iso19111.model.ProjectedCRS.coordinate_system' (α := α) projected)).size) | Gen.iso19111.model.Crs.Vertical _ => some (1 : Int) | _ => none

@[nospecialize] def Gen.iso19111.bound_ops.step_source {α : Type} [Num α] (step : (Gen.iso19111.model.ConcatenatedStep α)) : (Option (Gen.iso19111.model.Crs α)) :=
  if step.reverse = true then (Gen.iso19111.model.CoordinateOperation.target_shared (α := α) step.operation) else (Gen.iso19111.model.CoordinateOperation.source_shared (α := α) step.operation)

@[nospecialize] def Gen.iso19111.bound_ops.step_target {α : Type} [Num α] (step : (Gen.iso19111.model.ConcatenatedStep α)) : (Option (Gen.iso19111.model.Crs α)) :=
  if step.reverse = true then (Gen.iso19111.model.CoordinateOperation.source_shared (α := α) step.operation) else (Gen.iso19111.model.CoordinateOperation.target_shared (α := α) step.operation)

set_option genInjectivity false in
set_option genSizeOf false in
structure Gen.iso19111.bound_ops.set_endpoints_update_inverse.Cycle (α : Type) [Num α] where
  iso19111_bound_ops_set_endpoints_update_inverse : ∀ (operation : (Gen.iso19111.model.CoordinateOperation α)) (source : (Gen.iso19111.model.Crs α)) (target : (Gen.iso19111.model.Crs α)), (Gen.iso19111.model.CoordinateOperation α)
  iso19111_bound_ops_set_step_endpoints : ∀ (step : (Gen.iso19111.model.ConcatenatedStep α)) (source : (Gen.iso19111.model.Crs α)) (target : (Gen.iso19111.model.Crs α)), (Gen.iso19111.model.ConcatenatedStep α)

@[nospecialize] def Gen.iso19111.bound_ops.set_endpoints_update_inverse.once {α : Type} [Num α] (rec' : Unit → Gen.iso19111.bound_ops.set_endpoints_update_inverse.Cycle α) (operation : (Gen.iso19111.model.CoordinateOperation α)) (source : (Gen.iso19111.model.Crs α)) (target : (Gen.iso19111.model.Crs α)) : (Gen.iso19111.model.CoordinateOperation α) := Id.run do
  let mut operation := operation
  let (source'1, target'2) := (Gen.iso19111.model.Crs.share (α := α) source, Gen.iso19111.model.Crs.share (α := α) target)
  let t'4 := Gen.iso19111.bound_ops.set_endpoints (α := α) operation source'1 target'2
  operation := t'4
  match operation with
  | Gen.iso19111.model.CoordinateOperation.Concatenated concatenated =>
    let mut concatenated := concatenated
    let t'7 := (0 : Int)
    if 0 ≤ t'7 ∧ t'7 < Int.ofNat concatenated.steps.size then
      let t'10 := t'7
      match (Gen.iso19111.bound_ops.step_target (α := α)) (Rs.idx concatenated.steps t'10) with
      | some first_target =>
        let t'12 := (rec' ()).iso19111_bound_ops_set_step_endpoints (Rs.idx concatenated.steps t'10) source'1 first_target
        concatenated := ({ concatenated with steps := Rs.setIdx concatenated.steps t'10 t'12 } : (Gen.iso19111.model.ConcatenatedOperation α))
        operation := Gen.iso19111.model.CoordinateOperation.Concatenated concatenated
      | _ =>
        pure ()
    let t'14 := Int.ofNat concatenated.steps.size - 1
    if 0 ≤ t'14 ∧ t'14 < Int.ofNat concatenated.steps.size then
      let t'17 := t'14
      match (Gen.iso19111.bound_ops.step_source (α := α)) (Rs.idx concatenated.steps t'17) with
      | some last_source =>
        let t'19 := (rec' ()).iso19111_bound_ops_set_step_endpoints (Rs.idx concatenated.steps t'17) last_source target'2
        concatenated := ({ concatenated with steps := Rs.setIdx concatenated.steps t'17 t'19 } : (Gen.iso19111.model.ConcatenatedOperation α))
        operation := Gen.iso19111.model.CoordinateOperation.Concatenated concatenated
      | _ =>
        pure ()
  | _ =>
    pure ()
  return operation

@[nospecialize] def Gen.iso19111.bound_ops.set_step_endpoints.once {α : Type} [Num α] (rec' : Unit → Gen.iso19111.bound_ops.set_endpoints_update_inverse.Cycle α) (step : (Gen.iso19111.model.ConcatenatedStep α)) (source : (Gen.iso19111.model.Crs α)) (target : (Gen.iso19111.model.Crs α)) : (Gen.iso19111.model.ConcatenatedStep α) := Id.run do
  let mut step := step
  if step.reverse = true then
    let t'2 := (rec' ()).iso19111_bound_ops_set_endpoints_update_inverse step.operation target source
    step := ({ step with operation := t'2 } : (Gen.iso19111.model.ConcatenatedStep α))
  else
    let t'4 := (rec' ()).iso19111_bound_ops_set_endpoints_update_inverse step.operation source target
    step := ({ step with operation := t'4 } : (Gen.iso19111.model.ConcatenatedStep α))
  return step

@[nospecialize] def Gen.iso19111.bound_ops.set_endpoints_update_inverse.deep {α : Type} [Num α] (n : Nat) : Unit → Gen.iso19111.bound_ops.set_endpoints_update_inverse.Cycle α :=
  match n with
  | 0 => fun _ => {
      iso19111_bound_ops_set_endpoints_update_inverse := fun operation source target => default
      iso19111_bound_ops_set_step_endpoints := fun step source target => default
    }
  | n + 1 => fun _ => {
      iso19111_bound_ops_set_endpoints_update_inverse := fun operation source target => Gen.iso19111.bound_ops.set_endpoints_update_inverse.once (α := α) (Gen.iso19111.bound_ops.set_endpoints_update_inverse.deep (α := α) n) operation source target
      iso19111_bound_ops_set_step_endpoints := fun step source target => Gen.iso19111.bound_ops.set_step_endpoints.once (α := α) (Gen.iso19111.bound_ops.set_endpoints_update_inverse.deep (α := α) n) step source target
    }

@[nospecialize] def Gen.iso19111.bound_ops.set_endpoints_update_inverse {α : Type} [Num α] (operation : (Gen.iso19111.model.CoordinateOperation α)) (source : (Gen.iso19111.model.Crs α)) (target : (Gen.iso19111.model.Crs α)) : (Gen.iso19111.model.CoordinateOperation α) :=
  Gen.iso19111.bound_ops.set_endpoints_update_inverse.once (α := α) (Gen.iso19111.bound_ops.set_endpoints_update_inverse.deep (α := α) Rs.loopFuel) operation source target

@[nospecialize] def Gen.iso19111.bound_ops.set_step_endpoints {α : Type} [Num α] (step : (Gen.iso19111.model.ConcatenatedStep α)) (source : (Gen.iso19111.model.Crs α)) (target : (Gen.iso19111.model.Crs α)) : (Gen.iso19111.model.ConcatenatedStep α) :=
  Gen.iso19111.bound_ops.set_step_endpoints.once (α := α) (Gen.iso19111.bound_ops.set_endpoints_update_inverse.deep (α := α) Rs.loopFuel) step source target

end ProjModel
