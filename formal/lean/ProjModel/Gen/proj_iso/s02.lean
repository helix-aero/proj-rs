-- Written by formal/extract from src/proj_iso.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.engine.s00
import ProjModel.Gen.iso19111.model.s00
import ProjModel.Gen.iso19111.model.s01
import ProjModel.Gen.proj.raw.s01

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

partial def Gen.proj_iso.horizontal_part {α : Type} [Num α] (crs : (Gen.iso19111.model.Crs α)) : (Option (Gen.iso19111.model.Crs α)) :=
  match crs with | Gen.iso19111.model.Crs.Compound compound => (let t'1 := Gen.iso19111.model.CompoundCRS.components' (α := α) compound; (let part__2 := t'1; if ((part__2.size = 2)) then (let horizontal := Rs.idx part__2 0; let u_vertical := Rs.idx part__2 1; (Gen.proj_iso.horizontal_part (α := α)) horizontal) else (match t'1 with | _ => none))) | Gen.iso19111.model.Crs.Bound bound => (Gen.proj_iso.horizontal_part (α := α)) (Gen.iso19111.model.BoundCRS.source_crs (α := α) bound) | other => some other

def Gen.proj_iso.engineering_axes {α : Type} [Num α] (crs : (Gen.iso19111.model.Crs α)) : (Option (Array (Gen.iso19111.model.Axis α))) :=
  match crs with | Gen.iso19111.model.Crs.Engineering engineering => (match Gen.iso19111.model.EngineeringCRS.coordinate_system' (α := α) engineering with | Gen.iso19111.model.CoordinateSystem.Cartesian cartesian => some (Gen.iso19111.model.CartesianCS.axes' (α := α) cartesian) | _ => none) | _ => none

def Gen.proj_iso.is_geographic {α : Type} [Num α] (crs : (Gen.iso19111.model.Crs α)) : Bool :=
  match crs with | Gen.iso19111.model.Crs.Geographic _ | Gen.iso19111.model.Crs.Geodetic (Gen.iso19111.model.GeodeticCRS.Geographic _) => true | _ => false

def Gen.proj_iso.is_horizontal {α : Type} [Num α] (crs : (Gen.iso19111.model.Crs α)) : Bool :=
  (((Gen.proj_iso.is_geographic (α := α)) crs) || (match crs with | Gen.iso19111.model.Crs.Projected _ | Gen.iso19111.model.Crs.DerivedProjected _ | Gen.iso19111.model.Crs.Geodetic (Gen.iso19111.model.GeodeticCRS.Geocentric _) => true | _ => false)) || ((Gen.proj_iso.engineering_axes (α := α)) crs).isSome

structure Gen.proj_iso.Reported (α : Type) where
  operation : (Gen.iso19111.model.CoordinateOperation α)
  definition : String
deriving Inhabited

def Gen.proj_iso.is_step_list {α : Type} [Num α] (operation : (Gen.iso19111.model.CoordinateOperation α)) : Bool :=
  match operation with | Gen.iso19111.model.CoordinateOperation.Concatenated list => (if (¬ ((Gen.iso19111.model.ConcatenatedOperation.is_proj_based (α := α) list) = true)) then true else (match operation with | _ => false)) | _ => (match operation with | _ => false)

def Gen.proj_iso.step_error {α : Type} [Num α] (error : Gen.proj.raw.PairError) : Gen.engine.TransformError :=
  match error with | Gen.proj.raw.PairError.Step error'1 => error'1 | Gen.proj.raw.PairError.NoOperation => Gen.engine.TransformError.OutsideGrid

end ProjModel
