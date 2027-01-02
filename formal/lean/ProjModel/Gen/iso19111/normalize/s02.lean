-- Written by formal/extract from src/iso19111/normalize.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.iso19111.model.s00
import ProjModel.Gen.iso19111.model.s01
import ProjModel.Gen.iso19111.normalize.s00
import ProjModel.Gen.iso19111.normalize.s01
import ProjModel.Gen.iso19111.parammap.s01

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.iso19111.normalize.reverse_cartesian {α : Type} [Num α] (cs : (Gen.iso19111.model.CartesianCS α)) : (Gen.iso19111.model.CartesianCS α) := Id.run do
  let mut cs := cs
  cs := ({ cs with axes := Rs.setIdx (Rs.setIdx cs.axes (0 : Int) (Rs.idx cs.axes (1 : Int))) (1 : Int) (Rs.idx cs.axes (0 : Int)) } : (Gen.iso19111.model.CartesianCS α))
  cs := ({ cs with identified := ({ cs.identified with identifiers := #[] } : (Gen.iso19111.model.Identified α)) } : (Gen.iso19111.model.CartesianCS α))
  return cs

@[nospecialize] def Gen.iso19111.normalize.reverse_identified {α : Type} [Num α] (identified : (Gen.iso19111.model.Identified α)) (new_name : (Option String)) : (Gen.iso19111.model.Identified α) := Id.run do
  let mut identified := identified
  let REVERSED_SUFFIX : String := " (with axis order reversed)"
  let REMARKS_PREFIX : String := "Axis order reversed compared to "
  let name := identified.name
  identified := ({ identified with name := match new_name with | some new_name'1 => new_name'1 | none => (match Rs.stripSuffix name (Rs.pStr (Gen.iso19111.normalize.NORMALIZED_SUFFIX (α := α) : String)) with | some base => base | _ => (match Rs.stripSuffix name (Rs.pStr REVERSED_SUFFIX) with | some base => base | _ => name ++ (Gen.iso19111.normalize.NORMALIZED_SUFFIX (α := α) : String))) } : (Gen.iso19111.model.Identified α))
  let t'2 := identified.remarks
  identified := ({ identified with remarks := default } : (Gen.iso19111.model.Identified α))
  let remarks := t'2
  let mut t'3 : String := default
  let t'4 := identified.identifiers
  let part__5 := t'4
  if ((part__5.size = 1)) ∧ ((Rs.startsWith remarks (Rs.pStr REMARKS_PREFIX)) = true) then
    t'3 := ""
  else
    let part__6 := t'4
    if ((part__6.size = 1)) then
      let identifier := Rs.idx part__6 0
      let mut text := REMARKS_PREFIX ++ (Gen.iso19111.model.Identifier.code_space' (α := α) identifier) ++ ":" ++ (Gen.iso19111.model.Identifier.code' (α := α) identifier)
      if ¬ (remarks.isEmpty = true) then
        text := text ++ ". "
        text := text ++ remarks
      t'3 := text
    else
      match t'4 with
      | _ =>
        t'3 := remarks
  identified := ({ identified with remarks := t'3 } : (Gen.iso19111.model.Identified α))
  identified := ({ identified with identifiers := #[] } : (Gen.iso19111.model.Identified α))
  return identified

@[nospecialize] def Gen.iso19111.normalize.reversed_derived_projected {α : Type} [Num α] (derived : (Gen.iso19111.model.DerivedProjectedCRS α)) : (Gen.iso19111.model.DerivedProjectedCRS α) := Id.run do
  let mut reversed := derived
  match reversed.coordinate_system with
  | Gen.iso19111.model.CoordinateSystem.Cartesian cs =>
    let mut cs := cs
    let t'3 := Gen.iso19111.normalize.reverse_cartesian (α := α) cs
    cs := t'3
    reversed := ({ reversed with coordinate_system := Gen.iso19111.model.CoordinateSystem.Cartesian cs } : (Gen.iso19111.model.DerivedProjectedCRS α))
  | _ =>
    pure ()
  let t'6 := Gen.iso19111.normalize.reverse_identified (α := α) reversed.identified none
  reversed := ({ reversed with identified := t'6 } : (Gen.iso19111.model.DerivedProjectedCRS α))
  return reversed

@[nospecialize] def Gen.iso19111.normalize.reversed_geographic {α : Type} [Num α] (geographic : (Gen.iso19111.model.GeographicCRS α)) : (Gen.iso19111.model.GeographicCRS α) := Id.run do
  let mut reversed := geographic
  reversed := ({ reversed with coordinate_system := ({ reversed.coordinate_system with axes := Rs.setIdx (Rs.setIdx reversed.coordinate_system.axes (0 : Int) (Rs.idx reversed.coordinate_system.axes (1 : Int))) (1 : Int) (Rs.idx reversed.coordinate_system.axes (0 : Int)) } : (Gen.iso19111.model.EllipsoidalCS α)) } : (Gen.iso19111.model.GeographicCRS α))
  reversed := ({ reversed with coordinate_system := ({ reversed.coordinate_system with identified := ({ reversed.coordinate_system.identified with identifiers := #[] } : (Gen.iso19111.model.Identified α)) } : (Gen.iso19111.model.EllipsoidalCS α)) } : (Gen.iso19111.model.GeographicCRS α))
  let t'2 := Gen.iso19111.normalize.reverse_identified (α := α) reversed.identified none
  reversed := ({ reversed with identified := t'2 } : (Gen.iso19111.model.GeographicCRS α))
  return reversed

@[nospecialize] def Gen.iso19111.normalize.reversed_projected {α : Type} [Num α] (projected : (Gen.iso19111.model.ProjectedCRS α)) : (Gen.iso19111.model.ProjectedCRS α) := Id.run do
  let mut reversed := projected
  let t'2 := Gen.iso19111.normalize.reverse_cartesian (α := α) reversed.coordinate_system
  reversed := ({ reversed with coordinate_system := t'2 } : (Gen.iso19111.model.ProjectedCRS α))
  let t'4 := Gen.iso19111.normalize.reverse_identified (α := α) reversed.identified none
  reversed := ({ reversed with identified := t'4 } : (Gen.iso19111.model.ProjectedCRS α))
  return reversed

@[nospecialize] def Gen.iso19111.normalize.remarks_of {α : Type} [Num α] (operation : (Gen.iso19111.model.CoordinateOperation α)) : String :=
  match operation with | Gen.iso19111.model.CoordinateOperation.Conversion operation'1 => operation'1.identified.remarks | Gen.iso19111.model.CoordinateOperation.Transformation operation'2 => operation'2.identified.remarks | Gen.iso19111.model.CoordinateOperation.Concatenated operation'3 => operation'3.identified.remarks

@[nospecialize] def Gen.iso19111.normalize.must_axis_order_be_switched.once {α : Type} [Num α] (rec' : ∀ (crs : (Gen.iso19111.model.Crs α)), Bool) (crs : (Gen.iso19111.model.Crs α)) : Bool :=
  match crs with | Gen.iso19111.model.Crs.Compound compound => (Option.map (rec') (Rs.getO (Gen.iso19111.model.CompoundCRS.components' (α := α) compound) 0)).getD false | Gen.iso19111.model.Crs.Geographic crs'1 | Gen.iso19111.model.Crs.Geodetic (Gen.iso19111.model.GeodeticCRS.Geographic crs'1) => (Gen.iso19111.normalize.axes_are_switched (α := α)) (Gen.iso19111.model.EllipsoidalCS.axes' (α := α) (Gen.iso19111.model.GeographicCRS.coordinate_system' (α := α) crs'1)) | Gen.iso19111.model.Crs.Projected crs'2 => (Gen.iso19111.normalize.axes_are_switched (α := α)) (Gen.iso19111.model.CartesianCS.axes' (α := α) (Gen.iso19111.model.ProjectedCRS.coordinate_system' (α := α) crs'2)) | Gen.iso19111.model.Crs.Engineering crs'3 => (match Gen.iso19111.model.EngineeringCRS.coordinate_system' (α := α) crs'3 with | Gen.iso19111.model.CoordinateSystem.Cartesian cs => (Gen.iso19111.normalize.axes_are_switched (α := α)) (Gen.iso19111.model.CartesianCS.axes' (α := α) cs) | _ => false) | Gen.iso19111.model.Crs.DerivedProjected crs'4 => (match Gen.iso19111.model.DerivedProjectedCRS.coordinate_system' (α := α) crs'4 with | Gen.iso19111.model.CoordinateSystem.Cartesian cs => (Gen.iso19111.normalize.axes_are_switched (α := α)) (Gen.iso19111.model.CartesianCS.axes' (α := α) cs) | _ => false) | _ => false

@[nospecialize] def Gen.iso19111.normalize.must_axis_order_be_switched.deep {α : Type} [Num α] (n : Nat) : ∀ (crs : (Gen.iso19111.model.Crs α)), Bool :=
  match n with
  | 0 => fun crs => default
  | n + 1 => fun crs => Gen.iso19111.normalize.must_axis_order_be_switched.once (α := α) (Gen.iso19111.normalize.must_axis_order_be_switched.deep (α := α) n) crs

@[nospecialize] def Gen.iso19111.normalize.must_axis_order_be_switched {α : Type} [Num α] (crs : (Gen.iso19111.model.Crs α)) : Bool :=
  Gen.iso19111.normalize.must_axis_order_be_switched.once (α := α) (Gen.iso19111.normalize.must_axis_order_be_switched.deep (α := α) Rs.loopFuel) crs

@[nospecialize] def Gen.iso19111.normalize.operation_crs_pair {α : Type} [Num α] (operation : (Gen.iso19111.model.CoordinateOperation α)) : (Option ((Gen.iso19111.model.Crs α) × (Gen.iso19111.model.Crs α))) := do
  match operation with
  | Gen.iso19111.model.CoordinateOperation.Conversion operation'1 =>
    let t'3 ← Gen.iso19111.model.Conversion.source_crs (α := α) operation'1
    let t'4 ← Gen.iso19111.model.Conversion.target_crs (α := α) operation'1
    some (t'3, t'4)
  | Gen.iso19111.model.CoordinateOperation.Transformation operation'5 =>
    let t'7 ← Gen.iso19111.model.Transformation.source_crs (α := α) operation'5
    let t'8 ← Gen.iso19111.model.Transformation.target_crs (α := α) operation'5
    some (t'7, t'8)
  | Gen.iso19111.model.CoordinateOperation.Concatenated operation'9 =>
    Gen.iso19111.model.ConcatenatedOperation.crs_pair (α := α) operation'9

@[nospecialize] def Gen.iso19111.normalize.reversal_step {α : Type} [Num α] (source : (Gen.iso19111.model.Crs α)) (target : (Gen.iso19111.model.Crs α)) : (Option (Gen.iso19111.model.ConcatenatedStep α)) := do
  let t'1 ← (Gen.iso19111.parammap.method_by_code (α := α)) (Gen.iso19111.normalize.AXIS_ORDER_REVERSAL_2D (α := α) : Int)
  let mapped := t'1
  let conversion := ({ source_epoch := none, target_epoch := none, identified := Gen.iso19111.model.Identified.with_id (α := α) ((Gen.iso19111.model.Identified.named (α := α)) (Gen.iso19111.normalize.AXIS_ORDER_CHANGE_2D_NAME (α := α) : String)) "EPSG" (Gen.iso19111.normalize.AXIS_ORDER_CHANGE_2D (α := α) : String), method := ({ name := mapped.wkt2_name, code_space := "EPSG", code := toString (Gen.iso19111.normalize.AXIS_ORDER_REVERSAL_2D (α := α) : Int), parameters := #[] } : (Gen.iso19111.model.OperationMethod α)), parameters := #[], source := some source, target := some target, version := none, inverted := false, interpolation := none } : (Gen.iso19111.model.Conversion α))
  some ({ operation := Gen.iso19111.model.CoordinateOperation.Conversion conversion, reverse := false } : (Gen.iso19111.model.ConcatenatedStep α))

end ProjModel
