-- Written by formal/extract from src/iso19111/model.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.iso19111.crs_ops.s00
import ProjModel.Gen.iso19111.crs_ops.s03
import ProjModel.Gen.iso19111.equiv.s00
import ProjModel.Gen.iso19111.equiv.s02
import ProjModel.Gen.iso19111.factory.s03
import ProjModel.Gen.iso19111.json.s00
import ProjModel.Gen.iso19111.model.s00
import ProjModel.Gen.iso19111.model.s01
import ProjModel.Gen.iso19111.model.s03
import ProjModel.Gen.iso19111.pipeline.s00
import ProjModel.Gen.iso19111.pipeline.s01
import ProjModel.Gen.iso19111.transform_export.s02
import ProjModel.Gen.iso19111.transform_export.s03

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

def Gen.iso19111.model.Crs.is_dynamic_with {α : Type} [Num α] (self : (Gen.iso19111.model.Crs α)) (wgs84 : Gen.iso19111.crs_ops.Wgs84Dynamic) : Bool := Id.run do
  if (wgs84 = Gen.iso19111.crs_ops.Wgs84Dynamic.TreatAsDynamic) ∧ (((Gen.iso19111.crs_ops.named_wgs84 (α := α)) self) = true) then
    return true
  return Gen.iso19111.model.Crs.is_dynamic (α := α) self

opaque Gen.iso19111.model.Crs.bound_to_wgs84 {α : Type} [Num α] (a0 : (Gen.iso19111.model.Crs α)) (a1 : (Gen.iso19111.factory.DatabaseContext α)) : (Except Gen.iso19111.model.FactoryError (Option (Gen.iso19111.model.Crs α)))

def Gen.iso19111.model.Crs.create_bound_crs_to_wgs84_if_possible {α : Type} [Num α] (self : (Gen.iso19111.model.Crs α)) (db : (Gen.iso19111.factory.DatabaseContext α)) : (Gen.iso19111.model.Crs α) :=
  (Gen.iso19111.model.Crs.bound_to_wgs84 (α := α) self db).toOption.join.getD self

def Gen.iso19111.model.Transformation.export_steps {α : Type} [Num α] (self : (Gen.iso19111.model.Transformation α)) (formatter : Gen.iso19111.pipeline.PipelineFormatter) : (Except Gen.iso19111.model.FactoryError Gen.iso19111.pipeline.PipelineFormatter) := do
  let mut formatter := formatter
  if self.point_motion = true then
    let t'3 := Gen.iso19111.transform_export.point_motion_velocity_grid (α := α) self formatter
    match t'3 with
    | .ok t'2 =>
      formatter := t'2
    | .error _ => pure ()
    Except.map (fun _ => ()) t'3
    return formatter
  if self.inverted = true then
    let t'5 := Gen.iso19111.pipeline.PipelineFormatter.start_inversion (α := α) formatter
    formatter := t'5
    let forward := if (Gen.iso19111.model.Transformation.is_built_from_exports (α := α) self) = true then self else ({ self with source_epoch := self.target_epoch, target_epoch := self.source_epoch } : (Gen.iso19111.model.Transformation α))
    let t'7 ← Gen.iso19111.transform_export.export_forward (α := α) forward (Gen.iso19111.model.Transformation.target_crs (α := α) self) (Gen.iso19111.model.Transformation.source_crs (α := α) self) formatter
    formatter := t'7
    let t'9 := Gen.iso19111.pipeline.PipelineFormatter.stop_inversion (α := α) formatter
    formatter := t'9
    return formatter
  else
    let t'12 := Gen.iso19111.transform_export.export_forward (α := α) self (Gen.iso19111.model.Transformation.source_crs (α := α) self) (Gen.iso19111.model.Transformation.target_crs (α := α) self) formatter
    match t'12 with
    | .ok t'11 =>
      formatter := t'11
    | .error _ => pure ()
    Except.map (fun _ => ()) t'12
    return formatter

def Gen.iso19111.model.Transformation.export_to_proj_string {α : Type} [Num α] (self : (Gen.iso19111.model.Transformation α)) (lines : Gen.iso19111.pipeline.ProjLines) : (Except Gen.iso19111.model.FactoryError String) := do
  let mut formatter := Gen.iso19111.pipeline.PipelineFormatter.with_grid_steps (α := α) ((Gen.iso19111.pipeline.PipelineFormatter.with_grid_names (α := α)) #[])
  let t'2 ← Gen.iso19111.model.Transformation.export_steps (α := α) self formatter
  formatter := t'2
  return Gen.iso19111.pipeline.PipelineFormatter.finish (α := α) formatter lines

opaque Gen.iso19111.model.CompoundCRS.identify_with {α : Type} [Num α] (a0 : (Gen.iso19111.model.CompoundCRS α)) (a1 : (Option (Gen.iso19111.factory.AuthorityFactory α))) : (Array ((Gen.iso19111.model.Crs α) × Int))

opaque Gen.iso19111.model.VerticalCRS.identify_with {α : Type} [Num α] (a0 : (Gen.iso19111.model.VerticalCRS α)) (a1 : (Option (Gen.iso19111.factory.AuthorityFactory α))) : (Array ((Gen.iso19111.model.Crs α) × Int))

def Gen.iso19111.model.Transformation.with_proj_grid_names {α : Type} [Num α] (self : (Gen.iso19111.model.Transformation α)) (db : (Gen.iso19111.factory.DatabaseContext α)) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.Transformation α)) := do
  let mut self := self
  for t'2 in Rs.rangeI 0 (Int.ofNat self.parameters.size) do
    let t'5 := t'2
    match (Rs.idx self.parameters t'5).value with
    | Gen.iso19111.model.ParameterValue.Filename name =>
      let t'6 ← Gen.iso19111.factory.DatabaseContext.proj_grid_name (α := α) db name
      match t'6 with
      | some proj_name =>
        self := ({ self with parameters := Rs.setIdx self.parameters t'5 ({ (Rs.idx self.parameters t'5) with value := Gen.iso19111.model.ParameterValue.Filename proj_name } : (Gen.iso19111.model.Parameter α)) } : (Gen.iso19111.model.Transformation α))
      | _ =>
        pure ()
    | _ =>
      pure ()
  return self

opaque Gen.iso19111.model.CoordinateSystem.export_to_json_with {α : Type} [Num α] (a0 : (Gen.iso19111.model.CoordinateSystem α)) (a1 : (Gen.iso19111.factory.DatabaseContext α)) (a2 : Gen.iso19111.json.JsonFormat) : (Except Gen.iso19111.model.FactoryError String)

def Gen.iso19111.model.VerticalCRS.datum_non_null {α : Type} [Num α] (self : (Gen.iso19111.model.VerticalCRS α)) (db : (Gen.iso19111.factory.DatabaseContext α)) : (Option (Gen.iso19111.model.VerticalReferenceFrame α)) := do
  match Gen.iso19111.model.VerticalCRS.datum' (α := α) self with
  | some datum =>
    return (← some datum)
  | _ =>
    pure ()
  let t'3 ← Gen.iso19111.model.VerticalCRS.datum_ensemble (α := α) self
  let ensemble := t'3
  let registered := (Rs.getO (Gen.iso19111.model.DatumEnsemble.identifiers (α := α) ensemble) 0).bind (fun (id' : Gen.iso19111.model.Identifier) => (Gen.iso19111.factory.AuthorityFactory.create_vertical_datum (α := α) ((Gen.iso19111.factory.AuthorityFactory.create (α := α)) db (Gen.iso19111.model.Identifier.code_space' (α := α) id')) (Gen.iso19111.model.Identifier.code' (α := α) id')).toOption)
  some (registered.getD ((Gen.iso19111.model.VerticalReferenceFrame.named (α := α)) (Gen.iso19111.model.DatumEnsemble.name (α := α) ensemble)))

def Gen.iso19111.model.VerticalCRS.same_datum {α : Type} [Num α] (self : (Gen.iso19111.model.VerticalCRS α)) (other : (Gen.iso19111.model.VerticalCRS α)) (db : (Gen.iso19111.factory.DatabaseContext α)) : Bool :=
  match (Gen.iso19111.model.VerticalCRS.datum_non_null (α := α) self db, Gen.iso19111.model.VerticalCRS.datum_non_null (α := α) other db) with | (some left, some right) => (Gen.iso19111.equiv.vertical_equivalent (α := α)) left right Gen.iso19111.equiv.Equivalence.Equivalent | _ => false

end ProjModel
