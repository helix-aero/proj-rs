-- Written by formal/extract from src/iso19111/compound.rs. Do not edit.
import ProjModel.Text
import ProjModel.Gen.context
import ProjModel.Gen.iso19111.bound_ops
import ProjModel.Gen.iso19111.derived

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

def Gen.iso19111.compound.BALLPARK_VERTICAL_TRANSFORMATION {α : Type} [Num α] : String :=
  "ballpark vertical transformation"

inductive Gen.iso19111.compound.EndOfStep where
  | Source
  | Target
deriving Inhabited, Repr, DecidableEq
def Gen.iso19111.compound.EndOfStep.toIdx : Gen.iso19111.compound.EndOfStep → Int
  | .Source => 0
  | .Target => 1

def Gen.iso19111.compound.NULL_GEOGRAPHIC_OFFSET {α : Type} [Num α] : String :=
  "Null geographic offset"

def Gen.iso19111.compound.ballpark_scale {α : Type} [Num α] (src : (Gen.iso19111.model.Axis α)) (dst : (Option (Gen.iso19111.model.Axis α))) : (Option α) := Id.run do
  let conv_src := Gen.iso19111.model.UnitOfMeasure.conversion_to_si (α := α) (Gen.iso19111.model.Axis.unit' (α := α) src)
  let conv_dst := (Option.map (fun (axis : (Gen.iso19111.model.Axis α)) => Gen.iso19111.model.UnitOfMeasure.conversion_to_si (α := α) (Gen.iso19111.model.Axis.unit' (α := α) axis)) dst).getD (1.0 : α)
  if Num.eq conv_dst (0.0 : α) then
    return none
  let dst_up := (Option.map (fun (axis : (Gen.iso19111.model.Axis α)) => decide ((Gen.iso19111.model.Axis.direction' (α := α) axis) = "up")) dst).getD true
  let dst_down := (Option.map (fun (axis : (Gen.iso19111.model.Axis α)) => decide ((Gen.iso19111.model.Axis.direction' (α := α) axis) = "down")) dst).getD false
  let src_up := decide ((Gen.iso19111.model.Axis.direction' (α := α) src) = "up")
  let src_down := decide ((Gen.iso19111.model.Axis.direction' (α := α) src) = "down")
  let reversal := (src_up && dst_down) || (src_down && dst_up)
  let factor := conv_src / conv_dst
  return some (if reversal = true then (-factor) else factor)

def Gen.iso19111.compound.cgvd_transition {α : Type} [Num α] (vertical : (Gen.iso19111.model.VerticalCRS α)) (other : (Gen.iso19111.model.VerticalCRS α)) : Bool :=
  (let grid := Option.map (Gen.iso19111.model.GeoidModel.name' (α := α)) (Rs.getO (Gen.iso19111.model.VerticalCRS.geoid_models' (α := α) vertical) 0); let to_2013a := fun (year : String) => (decide ((Gen.iso19111.model.VerticalCRS.name (α := α) other) = ("CGVD2013a(" ++ year ++ ") height"))) && (Gen.iso19111.model.VerticalCRS.geoid_models' (α := α) other).isEmpty; (decide ((Gen.iso19111.model.VerticalCRS.name (α := α) vertical) = "CGVD28 height")) && (match grid with | .some "HT2_1997" => to_2013a "1997" | .some "HT2_2002" => to_2013a "2002" | .some "HT2_2010" => to_2013a "2010" | _ => false))

partial def Gen.iso19111.compound.flat_operations {α : Type} [Num α] (operation : (Gen.iso19111.model.CoordinateOperation α)) : (Array (Gen.iso19111.model.CoordinateOperation α)) :=
  match operation with | Gen.iso19111.model.CoordinateOperation.Concatenated concatenated => (Gen.iso19111.model.ConcatenatedOperation.steps' (α := α) concatenated).flatMap (fun (step : (Gen.iso19111.model.ConcatenatedStep α)) => (Gen.iso19111.compound.flat_operations (α := α)) (Gen.iso19111.model.ConcatenatedStep.operation' (α := α) step)) | other => #[other]

def Gen.iso19111.compound.geographic_datum_name {α : Type} [Num α] (geog : (Gen.iso19111.model.GeographicCRS α)) : (Option String) :=
  (Option.map (fun (datum : (Gen.iso19111.model.GeodeticReferenceFrame α)) => Gen.iso19111.model.GeodeticReferenceFrame.name (α := α) datum) (Gen.iso19111.model.GeographicCRS.datum' (α := α) geog)).or (Option.map (fun (ensemble : (Gen.iso19111.model.DatumEnsemble α)) => Gen.iso19111.model.DatumEnsemble.name (α := α) ensemble) (Gen.iso19111.model.GeographicCRS.datum_ensemble (α := α) geog))

def Gen.iso19111.compound.horizontal_axes_reversed {α : Type} [Num α] (src : (Gen.iso19111.model.GeographicCRS α)) (dst : (Gen.iso19111.model.GeographicCRS α)) : Bool := Id.run do
  let first := fun (geographic : (Gen.iso19111.model.GeographicCRS α)) => Option.map (fun (axis : (Gen.iso19111.model.Axis α)) => Rs.lower (Gen.iso19111.model.Axis.direction' (α := α) axis)) (Rs.getO (Gen.iso19111.model.EllipsoidalCS.axes' (α := α) (Gen.iso19111.model.GeographicCRS.coordinate_system' (α := α) geographic)) 0)
  let (.some src'1, .some dst'2) := (first src, first dst)
    | return false
  let latitude := fun (direction : String) => (decide (direction = "north")) || (decide (direction = "south"))
  let longitude := fun (direction : String) => (decide (direction = "east")) || (decide (direction = "west"))
  return ((latitude src'1) && (longitude dst'2)) || ((longitude src'1) && (latitude dst'2))

def Gen.iso19111.compound.vertical_si {α : Type} [Num α] (geographic : (Gen.iso19111.model.GeographicCRS α)) : α :=
  (Option.map (fun (axis : (Gen.iso19111.model.Axis α)) => Gen.iso19111.model.UnitOfMeasure.conversion_to_si (α := α) (Gen.iso19111.model.Axis.unit' (α := α) axis)) (Rs.getO (Gen.iso19111.model.EllipsoidalCS.axes' (α := α) (Gen.iso19111.model.GeographicCRS.coordinate_system' (α := α) geographic)) (2 : Int))).getD (1.0 : α)

def Gen.iso19111.compound.geographic_height_change {α : Type} [Num α] (source : (Gen.iso19111.model.Crs α)) (target : (Gen.iso19111.model.Crs α)) : (Option (Gen.iso19111.model.CoordinateOperation α)) := do
  let t'1 ← (Gen.iso19111.factory.geographic_of (α := α)) source
  let t'2 ← (Gen.iso19111.factory.geographic_of (α := α)) target
  let (src, dst) := (t'1, t'2)
  if (¬ (((Gen.iso19111.equiv.same_geodetic_datum (α := α)) source target) = true)) ∨ (((Gen.iso19111.compound.horizontal_axes_reversed (α := α)) src dst) = true) then
    return (← none)
  let src_factor := (Gen.iso19111.compound.vertical_si (α := α)) src
  let dst_factor := (Gen.iso19111.compound.vertical_si (α := α)) dst
  if (Num.eq src_factor dst_factor) ∨ (Num.eq dst_factor (0.0 : α)) then
    return (← none)
  let name := "Transformation from " ++ (Gen.iso19111.model.Crs.name (α := α) source) ++ " to " ++ (Gen.iso19111.model.Crs.name (α := α) target)
  Option.map Gen.iso19111.model.CoordinateOperation.Transformation ((Gen.iso19111.model.Transformation.create_from_code (α := α)) (Gen.iso19111.buildop.OpProps.name' (α := α) (Gen.iso19111.buildop.OpProps.new (α := α)) name) source target (1069 : Int) #[(Gen.iso19111.model.ParameterValue.scale (α := α)) (src_factor / dst_factor)] (Gen.iso19111.factory.world_extent (α := α))).toOption

def Gen.iso19111.compound.get_remarks {α : Type} [Num α] (operations : (Array (Gen.iso19111.model.CoordinateOperation α))) : String := Id.run do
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
    | .some identifier =>
      let mut authority := Gen.iso19111.model.Identifier.code_space' (α := α) identifier
      match (Rs.stripPrefix authority (Rs.pStr "INVERSE(")).bind (fun (text : String) => (Rs.stripSuffix text (Rs.pChar ')'))) with
      | .some inner =>
        authority := inner
      | _ =>
        pure ()
      match (Rs.stripPrefix authority (Rs.pStr "DERIVED_FROM(")).bind (fun (text : String) => (Rs.stripSuffix text (Rs.pChar ')'))) with
      | .some inner =>
        authority := inner
      | _ =>
        pure ()
      remarks := remarks ++ (" (" ++ authority ++ ":" ++ (Gen.iso19111.model.Identifier.code' (α := α) identifier) ++ ")")
    | _ =>
      pure ()
    remarks := (remarks ++ ": ")
    remarks := remarks ++ own
  return remarks

def Gen.iso19111.compound.get_step_count {α : Type} [Num α] (operation : (Gen.iso19111.model.CoordinateOperation α)) : Int :=
  match operation with | Gen.iso19111.model.CoordinateOperation.Concatenated concatenated => Int.ofNat concatenated.steps.size | _ => (1 : Int)

partial def Gen.iso19111.compound.has_identifiers {α : Type} [Num α] (operation : (Gen.iso19111.model.CoordinateOperation α)) : Bool := Id.run do
  if ¬ ((Gen.iso19111.model.CoordinateOperation.identifiers (α := α) operation).isEmpty = true) then
    return true
  match operation with
  | Gen.iso19111.model.CoordinateOperation.Concatenated concatenated =>
    return (Gen.iso19111.model.ConcatenatedOperation.steps' (α := α) concatenated).any (fun (step : (Gen.iso19111.model.ConcatenatedStep α)) => (Gen.iso19111.compound.has_identifiers (α := α)) (Gen.iso19111.model.ConcatenatedStep.operation' (α := α) step))
  | _ =>
    return false

def Gen.iso19111.compound.improves {α : Type} [Num α] (accuracy : α) (steps : Int) (best : (α × Int)) : Bool :=
  (decide (accuracy ≥ (0.0 : α))) && (((decide (best.1 < (0.0 : α))) || (decide (accuracy < best.1))) || ((decide (Num.eq accuracy best.1)) && (decide (steps < best.2))))

def Gen.iso19111.compound.is_ballpark_vertical {α : Type} [Num α] (operation : (Gen.iso19111.model.CoordinateOperation α)) : Bool :=
  Rs.contains (Gen.iso19111.model.CoordinateOperation.name (α := α) operation) (Rs.pStr (Gen.iso19111.compound.BALLPARK_VERTICAL_TRANSFORMATION (α := α) : String))

def Gen.iso19111.compound.is_etrs89_ensemble_pair {α : Type} [Num α] (first : (Gen.iso19111.model.CoordinateOperation α)) (second : (Gen.iso19111.model.CoordinateOperation α)) (largest : α) : Bool := Id.run do
  let ACCURACY_ENSEMBLE_ETRS89 : α := (0.1 : α)
  let (.some crs1, .some middle, .some crs2) := ((Gen.iso19111.bound_ops.operation_source (α := α)) first, (Gen.iso19111.bound_ops.operation_target (α := α)) first, (Gen.iso19111.bound_ops.operation_target (α := α)) second)
    | return false
  return (((decide (largest ≤ ACCURACY_ENSEMBLE_ETRS89)) && ((decide ((Gen.iso19111.model.Crs.name (α := α) middle) = "ETRS89")) || (Rs.startsWith (Gen.iso19111.model.Crs.name (α := α) middle) (Rs.pStr "ETRF")))) && (Rs.startsWith (Gen.iso19111.model.Crs.name (α := α) crs1) (Rs.pStr "ETRS89-"))) && (Rs.startsWith (Gen.iso19111.model.Crs.name (α := α) crs2) (Rs.pStr "ETRS89-"))

def Gen.iso19111.compound.is_null_offset {α : Type} [Num α] (operation : (Gen.iso19111.model.CoordinateOperation α)) : Bool :=
  (Rs.startsWith (Gen.iso19111.model.CoordinateOperation.name (α := α) operation) (Rs.pStr (Gen.iso19111.compound.NULL_GEOGRAPHIC_OFFSET (α := α) : String))) && (!(Rs.contains (Gen.iso19111.model.CoordinateOperation.name (α := α) operation) (Rs.pStr " + ")))

def Gen.iso19111.compound.is_same_datum_unit_change {α : Type} [Num α] (transformation : (Gen.iso19111.model.Transformation α)) : Bool :=
  (decide ((Gen.iso19111.model.OperationMethod.code' (α := α) (Gen.iso19111.model.Transformation.method' (α := α) transformation)) = "1069")) && (!(Rs.contains (Rs.lower (Gen.iso19111.model.Transformation.name (α := α) transformation)) (Rs.pStr "ballpark")))

def Gen.iso19111.compound.is_synthesized_ballpark {α : Type} [Num α] (operation : (Gen.iso19111.model.CoordinateOperation α)) : Bool :=
  Rs.contains (Gen.iso19111.model.CoordinateOperation.name (α := α) operation) (Rs.pStr "(ballpark vertical transformation, without ellipsoid height to vertical height correction)")

def Gen.iso19111.compound.is_transformation_step {α : Type} [Num α] (operation : (Gen.iso19111.model.CoordinateOperation α)) : Bool :=
  match operation with | Gen.iso19111.model.CoordinateOperation.Transformation transformation => (if (((Gen.iso19111.model.OperationMethod.code' (α := α) (Gen.iso19111.model.Transformation.method' (α := α) transformation)) ≠ "9602") ∧ (¬ ((Gen.iso19111.model.Transformation.is_point_motion (α := α) transformation) = true))) then true else (match operation with | _ => false)) | _ => (match operation with | _ => false)

def Gen.iso19111.compound.normalize_2d_3d_in_name {α : Type} [Num α] (name : String) : String :=
  #[" (2D)", " (geographic3D horizontal)", " (geog2D)", " (geog3D)"].foldl (fun (out : String) (pattern : String) => Rs.replace out (Rs.pStr pattern) "") name

def Gen.iso19111.compound.qualifier {α : Type} [Num α] (crs : (Gen.iso19111.model.Crs α)) : String := Id.run do
  match (Gen.iso19111.factory.geographic_of (α := α)) crs with
  | .some geog =>
    if (Int.ofNat (Gen.iso19111.model.EllipsoidalCS.axes' (α := α) (Gen.iso19111.model.GeographicCRS.coordinate_system' (α := α) geog)).size) = (2 : Int) then
      return " (geog2D)"
    else
      return " (geog3D)"
  | _ =>
    pure ()
  match crs with
  | Gen.iso19111.model.Crs.Geodetic (Gen.iso19111.model.GeodeticCRS.Geocentric _) =>
    return " (geocentric)"
  | _ =>
    return ""

def Gen.iso19111.compound.op_name {α : Type} [Num α] (prefix' : String) (source : (Gen.iso19111.model.Crs α)) (target : (Gen.iso19111.model.Crs α)) : String := Id.run do
  let (source_name, target_name) := (Gen.iso19111.model.Crs.name (α := α) source, Gen.iso19111.model.Crs.name (α := α) target)
  let (source_qualifier, target_qualifier) := ("", "")
  let mut source_qualifier := source_qualifier
  let mut target_qualifier := target_qualifier
  if source_name = target_name then
    source_qualifier := (Gen.iso19111.compound.qualifier (α := α)) source
    target_qualifier := (Gen.iso19111.compound.qualifier (α := α)) target
    if source_qualifier = target_qualifier then
      source_qualifier := ""
      target_qualifier := ""
  return prefix' ++ " from " ++ source_name ++ source_qualifier ++ " to " ++ target_name ++ target_qualifier

def Gen.iso19111.compound.null_offset {α : Type} [Num α] (source : (Gen.iso19111.model.Crs α)) (target : (Gen.iso19111.model.Crs α)) : (Option (Gen.iso19111.model.CoordinateOperation α)) := do
  let t'1 ← (Gen.iso19111.factory.geographic_of (α := α)) source
  let t'2 ← (Gen.iso19111.factory.geographic_of (α := α)) target
  let (src, dst) := (t'1, t'2)
  if ¬ (((Gen.iso19111.equiv.same_geodetic_datum (α := α)) source target) = true) then
    return (← none)
  let meridian := fun (crs : (Gen.iso19111.model.Crs α)) => Option.map (fun (frame : (Gen.iso19111.model.GeodeticReferenceFrame α)) => Gen.iso19111.model.Measure.si_value (α := α) (Gen.iso19111.model.PrimeMeridian.longitude' (α := α) (Gen.iso19111.model.GeodeticReferenceFrame.prime_meridian' (α := α) frame))) ((Gen.iso19111.equiv.geodetic_frame (α := α)) crs)
  if (match (meridian source), (meridian target) with | some x, some y => (decide (Num.eq x y)) | none, none => true | _, _ => false) = false then
    return (← none)
  let vertical_factor := fun (geog : (Gen.iso19111.model.GeographicCRS α)) => (Option.map (fun (axis : (Gen.iso19111.model.Axis α)) => Gen.iso19111.model.UnitOfMeasure.conversion_to_si (α := α) (Gen.iso19111.model.Axis.unit' (α := α) axis)) (Rs.getO (Gen.iso19111.model.EllipsoidalCS.axes' (α := α) (Gen.iso19111.model.GeographicCRS.coordinate_system' (α := α) geog)) (2 : Int))).getD (1.0 : α)
  if ¬ Num.eq (vertical_factor src) (vertical_factor dst) then
    return (← none)
  let three_d := (decide ((Int.ofNat (Gen.iso19111.model.EllipsoidalCS.axes' (α := α) (Gen.iso19111.model.GeographicCRS.coordinate_system' (α := α) src)).size) = (3 : Int))) || (decide ((Int.ofNat (Gen.iso19111.model.EllipsoidalCS.axes' (α := α) (Gen.iso19111.model.GeographicCRS.coordinate_system' (α := α) dst)).size) = (3 : Int)))
  let (code, values) := if three_d = true then ((9660 : Int), #[(Gen.iso19111.model.ParameterValue.angle (α := α)) (0.0 : α), (Gen.iso19111.model.ParameterValue.angle (α := α)) (0.0 : α), (Gen.iso19111.model.ParameterValue.length (α := α)) (0.0 : α)]) else ((9619 : Int), #[(Gen.iso19111.model.ParameterValue.angle (α := α)) (0.0 : α), (Gen.iso19111.model.ParameterValue.angle (α := α)) (0.0 : α)])
  let domain := (let t'3 := ((Gen.iso19111.factory.crs_extent (α := α)) source, (Gen.iso19111.factory.crs_extent (α := α)) target); match t'3 with | (.some left, .some right) => (if ((Gen.iso19111.model.ObjectDomain.is_equivalent_to (α := α) left right) = true) then left else (match t'3 with | _ => Gen.iso19111.factory.world_extent (α := α))) | _ => (match t'3 with | _ => Gen.iso19111.factory.world_extent (α := α)))
  let name := (Gen.iso19111.compound.op_name (α := α)) (Gen.iso19111.compound.NULL_GEOGRAPHIC_OFFSET (α := α) : String) source target
  let t'4 ← ((Gen.iso19111.model.Transformation.create_from_code (α := α)) (Gen.iso19111.buildop.OpProps.name' (α := α) (Gen.iso19111.buildop.OpProps.new (α := α)) name) source target code values domain).toOption
  let mut operation := t'4
  operation := ({ operation with accuracy := some (0.0 : α) } : (Gen.iso19111.model.Transformation α))
  some (Gen.iso19111.model.CoordinateOperation.Transformation operation)

def Gen.iso19111.compound.vertical_datum_name {α : Type} [Num α] (vertical : (Gen.iso19111.model.VerticalCRS α)) : (Option String) :=
  (Option.map (fun (datum : (Gen.iso19111.model.VerticalReferenceFrame α)) => Gen.iso19111.model.VerticalReferenceFrame.name (α := α) datum) (Gen.iso19111.model.VerticalCRS.datum' (α := α) vertical)).or (Option.map (fun (ensemble : (Gen.iso19111.model.DatumEnsemble α)) => Gen.iso19111.model.DatumEnsemble.name (α := α) ensemble) (Gen.iso19111.model.VerticalCRS.datum_ensemble (α := α) vertical))

def Gen.iso19111.compound.same_datum_derived_vertical {α : Type} [Num α] (vertical : (Gen.iso19111.model.Crs α)) (geographic : (Gen.iso19111.model.Crs α)) (horizontal : (Gen.iso19111.model.GeographicCRS α)) : (Option (Gen.iso19111.model.CoordinateOperation α)) := do
  let Gen.iso19111.model.Crs.Derived derived := vertical
    | return (← none)
  if (Gen.iso19111.niche.DerivedCRS.kind (α := α) derived) ≠ Gen.iso19111.niche.DerivedKind.Vertical then
    return (← none)
  let t'2 ← (Gen.iso19111.derived.derived_parts (α := α)) vertical
  let (conversion, base) := t'2
  let Gen.iso19111.model.Crs.Vertical base'3 := base
    | return (← none)
  let same_datum := (decide (((Gen.iso19111.compound.vertical_datum_name (α := α)) base'3) = (some "Ellipsoid"))) && ((Gen.iso19111.equiv.same_geodetic_datum (α := α)) (Gen.iso19111.model.Crs.Geographic horizontal) geographic)
  if same_datum then some (Gen.iso19111.model.CoordinateOperation.Conversion (Gen.iso19111.model.Conversion.inverse (α := α) conversion)) else none

mutual

partial def Gen.iso19111.compound.set_crss_update_inverse {α : Type} [Num α] (operation : (Gen.iso19111.model.CoordinateOperation α)) (source : (Gen.iso19111.model.Crs α)) (target : (Gen.iso19111.model.Crs α)) : (Gen.iso19111.model.CoordinateOperation α) := Id.run do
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
      let t'12 := Gen.iso19111.compound.update_step_end (α := α) (Rs.idx concatenated.steps t'10) Gen.iso19111.compound.EndOfStep.Source source'1
      concatenated := ({ concatenated with steps := Rs.setIdx concatenated.steps t'10 t'12 } : (Gen.iso19111.model.ConcatenatedOperation α))
      operation := Gen.iso19111.model.CoordinateOperation.Concatenated concatenated
    let t'14 := Int.ofNat concatenated.steps.size - 1
    if 0 ≤ t'14 ∧ t'14 < Int.ofNat concatenated.steps.size then
      let t'17 := t'14
      let t'19 := Gen.iso19111.compound.update_step_end (α := α) (Rs.idx concatenated.steps t'17) Gen.iso19111.compound.EndOfStep.Target target'2
      concatenated := ({ concatenated with steps := Rs.setIdx concatenated.steps t'17 t'19 } : (Gen.iso19111.model.ConcatenatedOperation α))
      operation := Gen.iso19111.model.CoordinateOperation.Concatenated concatenated
  return operation

partial def Gen.iso19111.compound.update_step_end {α : Type} [Num α] (step : (Gen.iso19111.model.ConcatenatedStep α)) (end' : Gen.iso19111.compound.EndOfStep) (crs : (Gen.iso19111.model.Crs α)) : (Gen.iso19111.model.ConcatenatedStep α) := Id.run do
  let mut step := step
  let stored_source := Gen.iso19111.model.CoordinateOperation.source_shared (α := α) step.operation
  let stored_target := Gen.iso19111.model.CoordinateOperation.target_shared (α := α) step.operation
  let (running_source, running_target) := if step.reverse = true then (stored_target, stored_source) else (stored_source, stored_target)
  let (new_source, new_target) := match end' with | Gen.iso19111.compound.EndOfStep.Source => (some crs, running_target) | Gen.iso19111.compound.EndOfStep.Target => (running_source, some crs)
  let (.some new_source'1, .some new_target'2) := (new_source, new_target)
    | return step
  if step.reverse = true then
    let t'4 := Gen.iso19111.compound.set_crss_update_inverse (α := α) step.operation new_target'2 new_source'1
    step := ({ step with operation := t'4 } : (Gen.iso19111.model.ConcatenatedStep α))
  else
    let t'6 := Gen.iso19111.compound.set_crss_update_inverse (α := α) step.operation new_source'1 new_target'2
    step := ({ step with operation := t'6 } : (Gen.iso19111.model.ConcatenatedStep α))
  return step

end

def Gen.iso19111.compound.stored_accuracy {α : Type} [Num α] (accuracy : α) : α :=
  (let fifteen := Num.expo 14 accuracy; let text := if (Rs.contains fifteen (Rs.pStr "9999999999")) = true then (Num.expo 13 accuracy) else fifteen; (Rs.parseF text : Except Unit α).toOption.getD accuracy)

def Gen.iso19111.compound.vertical_ballpark {α : Type} [Num α] (vertical : (Gen.iso19111.model.Crs α)) (vertical_crs : (Gen.iso19111.model.VerticalCRS α)) (horizontal_datum : (Option String)) (target_datum : (Option String)) (geog_dst : (Gen.iso19111.model.GeographicCRS α)) (target : (Gen.iso19111.model.Crs α)) : (Option (Gen.iso19111.model.CoordinateOperation α)) := do
  let t'1 ← (Gen.iso19111.compound.ballpark_scale (α := α)) (Gen.iso19111.model.VerticalCS.axis' (α := α) (Gen.iso19111.model.VerticalCRS.coordinate_system' (α := α) vertical_crs)) (Rs.getO (Gen.iso19111.model.EllipsoidalCS.axes' (α := α) (Gen.iso19111.model.GeographicCRS.coordinate_system' (α := α) geog_dst)) (2 : Int))
  let scale := t'1
  let vertical_datum := (Gen.iso19111.compound.vertical_datum_name (α := α)) vertical_crs
  let same_datum := match (vertical_datum, target_datum) with | (.some "Ellipsoid", .some target'2) => decide (horizontal_datum = (some target'2)) | (.some vertical'3, .some target'4) => decide (vertical'3 = target'4) | _ => false
  if same_datum = true then
    return (← none)
  let name := "Transformation from " ++ (Gen.iso19111.model.Crs.name (α := α) vertical) ++ " to " ++ (Gen.iso19111.model.Crs.name (α := α) target) ++ " (ballpark vertical transformation, without ellipsoid height to vertical height correction)"
  let domain := (let t'5 := ((Gen.iso19111.factory.crs_extent (α := α)) vertical, (Gen.iso19111.factory.crs_extent (α := α)) target); match t'5 with | (.some left, .some right) => (if ((Gen.iso19111.model.ObjectDomain.is_equivalent_to (α := α) left right) = true) then left else (match t'5 with | _ => Gen.iso19111.factory.world_extent (α := α))) | _ => (match t'5 with | _ => Gen.iso19111.factory.world_extent (α := α)))
  Option.map Gen.iso19111.model.CoordinateOperation.Transformation ((Gen.iso19111.model.Transformation.create_from_code (α := α)) (Gen.iso19111.buildop.OpProps.name' (α := α) (Gen.iso19111.buildop.OpProps.new (α := α)) name) vertical target (1069 : Int) #[(Gen.iso19111.model.ParameterValue.scale (α := α)) scale] domain).toOption

def Gen.iso19111.compound.vertical_metre_name {α : Type} [Num α] (name : String) : String := Id.run do
  if name.isEmpty = true then
    return "unnamed"
  let mut ret := name
  let mut have_original_unit := false
  if ((Rs.endsWith ret (Rs.pChar ')')) = true) then
    match Rs.rfind ret (Rs.pStr " (") with
    | .some pos =>
      have_original_unit := true
      ret := if pos < Rs.slen ret then Rs.sliceStr ret 0 pos else ret
    | _ =>
      pure ()
  match Rs.rfind ret (Rs.pStr " depth") with
  | .some pos =>
    ret := if pos < Rs.slen ret then Rs.sliceStr ret 0 pos else ret
    ret := ret ++ " height"
  | _ =>
    pure ()
  if ¬ (have_original_unit = true) then
    ret := ret ++ " (metre)"
  return ret

def Gen.iso19111.compound.vertical_metre_crs {α : Type} [Num α] (vertical : (Gen.iso19111.model.VerticalCRS α)) : (Gen.iso19111.model.VerticalCRS α) :=
  ({ identified := (Gen.iso19111.model.Identified.named (α := α)) ((Gen.iso19111.compound.vertical_metre_name (α := α)) (Gen.iso19111.model.VerticalCRS.name (α := α) vertical)), datum := vertical.datum, ensemble := vertical.ensemble, coordinate_system := (Gen.iso19111.model.VerticalCS.create_gravity_related_height (α := α)) (Gen.iso19111.model.UnitOfMeasure.metre (α := α)), geoid_models := #[] } : (Gen.iso19111.model.VerticalCRS α))

def Gen.iso19111.compound.vertical_to_vertical {α : Type} [Num α] (source : (Gen.iso19111.model.Crs α)) (target : (Gen.iso19111.model.Crs α)) : (Option (Gen.iso19111.model.CoordinateOperation α)) := do
  let (Gen.iso19111.model.Crs.Vertical src, Gen.iso19111.model.Crs.Vertical dst) := (source, target)
    | return (← none)
  let t'1 ← (Gen.iso19111.compound.ballpark_scale (α := α)) (Gen.iso19111.model.VerticalCS.axis' (α := α) (Gen.iso19111.model.VerticalCRS.coordinate_system' (α := α) src)) (some (Gen.iso19111.model.VerticalCS.axis' (α := α) (Gen.iso19111.model.VerticalCRS.coordinate_system' (α := α) dst)))
  let scale := t'1
  let domain := (let t'2 := ((Gen.iso19111.factory.crs_extent (α := α)) source, (Gen.iso19111.factory.crs_extent (α := α)) target); match t'2 with | (.some left, .some right) => (if ((Gen.iso19111.model.ObjectDomain.is_equivalent_to (α := α) left right) = true) then left else (match t'2 with | _ => Gen.iso19111.factory.world_extent (α := α))) | _ => (match t'2 with | _ => Gen.iso19111.factory.world_extent (α := α)))
  if ((Gen.iso19111.compound.vertical_datum_name (α := α)) src) ≠ ((Gen.iso19111.compound.vertical_datum_name (α := α)) dst) then
    return (← Option.map Gen.iso19111.model.CoordinateOperation.Transformation ((Gen.iso19111.model.Transformation.create_from_code (α := α)) (Gen.iso19111.buildop.OpProps.name' (α := α) (Gen.iso19111.buildop.OpProps.new (α := α)) ("Transformation from " ++ (Gen.iso19111.model.Crs.name (α := α) source) ++ " to " ++ (Gen.iso19111.model.Crs.name (α := α) target) ++ " (ballpark vertical transformation)")) source target (1069 : Int) #[(Gen.iso19111.model.ParameterValue.scale (α := α)) scale] domain).toOption)
  let (src_axis, dst_axis) := (Gen.iso19111.model.VerticalCS.axis' (α := α) (Gen.iso19111.model.VerticalCRS.coordinate_system' (α := α) src), Gen.iso19111.model.VerticalCS.axis' (α := α) (Gen.iso19111.model.VerticalCRS.coordinate_system' (α := α) dst))
  let reversal := ((decide ((Gen.iso19111.model.Axis.direction' (α := α) src_axis) = "up")) && (decide ((Gen.iso19111.model.Axis.direction' (α := α) dst_axis) = "down"))) || ((decide ((Gen.iso19111.model.Axis.direction' (α := α) src_axis) = "down")) && (decide ((Gen.iso19111.model.Axis.direction' (α := α) dst_axis) = "up")))
  let unit_changes := decide (¬ Num.eq (Gen.iso19111.model.UnitOfMeasure.conversion_to_si (α := α) (Gen.iso19111.model.Axis.unit' (α := α) src_axis)) (Gen.iso19111.model.UnitOfMeasure.conversion_to_si (α := α) (Gen.iso19111.model.Axis.unit' (α := α) dst_axis)))
  let props := Gen.iso19111.buildop.OpProps.name' (α := α) (Gen.iso19111.buildop.OpProps.new (α := α)) ("Conversion from " ++ (Gen.iso19111.model.Crs.name (α := α) source) ++ " to " ++ (Gen.iso19111.model.Crs.name (α := α) target))
  let conversion := if (unit_changes = true) ∨ (¬ (reversal = true)) then ((Gen.iso19111.model.Conversion.create_change_vertical_unit (α := α)) props scale) else ((Gen.iso19111.model.Conversion.create_height_depth_reversal (α := α)) props)
  let t'3 ← conversion.toOption
  let mut conversion'4 := Gen.iso19111.model.Conversion.with_endpoints (α := α) t'3 source target
  conversion'4 := ({ conversion'4 with identified := ({ conversion'4.identified with domains := #[domain] } : (Gen.iso19111.model.Identified α)) } : (Gen.iso19111.model.Conversion α))
  some (Gen.iso19111.model.CoordinateOperation.Conversion conversion'4)

def Gen.iso19111.compound.with_endpoints {α : Type} [Num α] (operation : (Gen.iso19111.model.CoordinateOperation α)) (source : (Gen.iso19111.model.Crs α)) (target : (Gen.iso19111.model.Crs α)) : (Gen.iso19111.model.CoordinateOperation α) := Id.run do
  let mut operation := operation
  let t'2 := Gen.iso19111.compound.set_crss_update_inverse (α := α) operation source target
  operation := t'2
  return operation

end ProjModel
