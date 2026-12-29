-- Written by formal/extract from src/proj.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.crs.s15
import ProjModel.Gen.crs.s17
import ProjModel.Gen.crs_text
import ProjModel.Gen.engine.s00
import ProjModel.Gen.engine.s02
import ProjModel.Gen.engine.s03
import ProjModel.Gen.gie_api.s00
import ProjModel.Gen.gie_api.s17
import ProjModel.Gen.iso19111.alternatives.s00
import ProjModel.Gen.iso19111.factory.s03
import ProjModel.Gen.iso19111.model.s00
import ProjModel.Gen.iso19111.model.s01
import ProjModel.Gen.iso19111.pipeline.s00
import ProjModel.Gen.network.s00
import ProjModel.Gen.network.s02
import ProjModel.Gen.proj.bounds.s00
import ProjModel.Gen.proj.bounds.s02
import ProjModel.Gen.proj.raw.s01
import ProjModel.Gen.proj.s00
import ProjModel.Gen.proj.s01
import ProjModel.Gen.proj.s03
import ProjModel.Gen.proj.s05
import ProjModel.Gen.proj.s17
import ProjModel.Gen.proj_info.s00
import ProjModel.Gen.proj_iso.s04
import ProjModel.Gen.proj_iso.s17

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.proj.Proj.map_xyzt {α : Type} [Num α] (self : (Gen.proj.Proj α)) (x : α) (y : α) (z : α) (t : α) (way : Gen.proj.Direction) (report : Gen.proj.Report) : (Except Gen.proj.ProjError (Gen.engine.Coord α)) := do
  let mut t'1 : (Except Gen.engine.TransformError (Gen.engine.Coord α)) := default
  match self.body with
  | Gen.proj.Body.Single =>
    throw Gen.proj.ProjError.NotATransform
  | Gen.proj.Body.Native op =>
    let coord := ({ x := x, y := y, z := z, t := t } : (Gen.engine.Coord α))
    match way with
    | Gen.proj.Direction.Inverse =>
      t'1 := Gen.engine.Operation.inverse (α := α) op coord
    | Gen.proj.Direction.Forward =>
      t'1 := Gen.engine.Operation.forward (α := α) op coord
  | Gen.proj.Body.Iso pipeline =>
    t'1 := Gen.proj_iso.IsoPipeline.map (α := α) pipeline ({ x := x, y := y, z := z, t := t } : (Gen.engine.Coord α)) way
  let mapped := t'1
  Except.mapError (fun (error : Gen.engine.TransformError) => (Gen.proj.Proj.facade_error (α := α)) error report) mapped

@[nospecialize] def Gen.proj.Proj.map_xyz {α : Type} [Num α] (self : (Gen.proj.Proj α)) (x : α) (y : α) (z : α) (way : Gen.proj.Direction) (report : Gen.proj.Report) : (Except Gen.proj.ProjError (Gen.engine.Coord α)) :=
  Gen.proj.Proj.map_xyzt (α := α) self x y z (0.0 : α) way report

@[nospecialize] def Gen.proj.Proj.map_or_inf {α : Type} [Num α] (self : (Gen.proj.Proj α)) (x : α) (y : α) (z : α) (direction : Gen.proj.Direction) : (α × α × α) :=
  match Gen.proj.Proj.map_xyz (α := α) self x y z direction Gen.proj.Report.Conversion with | .ok coord => (coord.x, coord.y, coord.z) | .error _ => ((Gen.proj.bounds.HUGE (α := α) : α), (Gen.proj.bounds.HUGE (α := α) : α), (Gen.proj.bounds.HUGE (α := α) : α))

@[nospecialize] def Gen.proj.Proj.bounds {α : Type} [Num α] (self : (Gen.proj.Proj α)) (direction : Gen.proj.Direction) (min' : (Array α)) (max' : (Array α)) (densify_pts : Int) (dims : Gen.proj.bounds.Dims) : (Except Gen.proj.ProjError ((Array α) × (Array α))) := do
  if ¬ ((decide ((0 : Int) ≤ densify_pts) && decide (densify_pts ≤ (10000 : Int))) = true) then
    throw (Gen.proj.ProjError.Conversion "densify_pts must be between 0-10000.")
  if (match self.body with | Gen.proj.Body.Single => true | _ => false) = true then
    throw (Gen.proj.ProjError.Conversion "NULL transformation not allowed.")
  if (Gen.proj.Proj.is_noop (α := α) self) = true then
    return (min', max')
  let t'1 ← Except.mapError (fun (_ : Unit) => Gen.proj.ProjError.Conversion "densify_pts is negative") (if 0 ≤ densify_pts ∧ densify_pts ≤ (2 ^ 64 - 1) then Except.ok densify_pts else Except.error ())
  let densify := t'1
  let opposite := Gen.proj.Direction.opposite (α := α) direction
  let degree_output := Gen.proj.Proj.degree_output (α := α) self direction
  let degree_input := Gen.proj.Proj.degree_output (α := α) self opposite
  if (degree_output = true) ∧ (densify < (2 : Int)) then
    throw (Gen.proj.ProjError.Conversion "densify_pts must be at least 2 if the output is geographic.")
  let mut t'2 : Gen.proj.bounds.Order := default
  if degree_input = true then
    let t'3 ← Gen.proj.Proj.axis_order (α := α) self opposite
    t'2 := t'3
  else
    t'2 := Gen.proj.bounds.Order.LonLat
  let mut t'4 : Gen.proj.bounds.Order := default
  if degree_output = true then
    let t'5 ← Gen.proj.Proj.axis_order (α := α) self direction
    t'4 := t'5
  else
    t'4 := Gen.proj.bounds.Order.LonLat
  let sides := ({ degree_input := degree_input, degree_output := degree_output, input_order := t'2, output_order := t'4, input_geocentric := false } : Gen.proj.bounds.Sides)
  let forward := fun (x : α) (y : α) (z : α) => Gen.proj.Proj.map_or_inf (α := α) self x y z direction
  let backward := fun (x : α) (y : α) (z : α) => Gen.proj.Proj.map_or_inf (α := α) self x y z opposite
  (Gen.proj.bounds.walk (α := α)) forward backward sides min' max' densify dims

@[nospecialize] def Gen.proj.Proj.convert_xyz {α : Type} [Num α] (self : (Gen.proj.Proj α)) (x : α) (y : α) (z : α) : (Except Gen.proj.ProjError (α × α × α)) := do
  let t'1 ← Gen.proj.Proj.map_xyz (α := α) self x y z Gen.proj.Direction.Forward Gen.proj.Report.Conversion
  let coord := t'1
  return (coord.x, coord.y, coord.z)

@[nospecialize] def Gen.proj.Proj.convert_xyzt {α : Type} [Num α] (self : (Gen.proj.Proj α)) (x : α) (y : α) (z : α) (t : α) : (Except Gen.proj.ProjError (α × α × α × α)) := do
  let t'1 ← Gen.proj.Proj.map_xyzt (α := α) self x y z t Gen.proj.Direction.Forward Gen.proj.Report.Conversion
  let coord := t'1
  return (coord.x, coord.y, coord.z, coord.t)

@[nospecialize] def Gen.proj.Proj.factors {α : Type} [Num α] (self : (Gen.proj.Proj α)) (lon : α) (lat : α) : (Except Gen.proj.ProjError (Gen.gie_api.Factors α)) :=
  match self.body with | Gen.proj.Body.Native op => Except.mapError (fun (_ : Gen.engine.TransformError) => Gen.proj.ProjError.InvalidCoordinate) (Gen.engine.Operation.factors (α := α) op lon lat) | Gen.proj.Body.Single => (Gen.gie_api.crs_factors (α := α)) self.definition lon lat | Gen.proj.Body.Iso _ => .error (Gen.proj.ProjError.Conversion "the factors of a CRS-to-CRS transform are not built")

@[nospecialize] def Gen.proj.Proj.new {α : Type} [Num α] (definition : String) : (Except Gen.proj.ProjCreateError (Gen.proj.Proj α)) := do
  let t'1 ← (Gen.proj.reject_nul (α := α)) definition
  if (Rs.trim definition).isEmpty = true then
    throw (Gen.proj.ProjCreateError.ProjError "empty definition")
  if ((Gen.proj.is_epsg (α := α)) definition) = true then
    let t'2 ← (Gen.crs.check_crs (α := α)) definition
    return (Gen.proj.built (α := α)) Gen.proj.Body.Single definition none
  if ((Gen.crs_text.is_crs_text (α := α)) definition) = true then
    match (Gen.crs.check_well_known (α := α)) definition with
    | .error error =>
      let t'3 ← Except.mapError (fun (_ : Gen.proj.ProjCreateError) => error) ((Gen.crs.check_readable (α := α)) definition)
    | _ =>
      pure ()
    return (Gen.proj.built (α := α)) Gen.proj.Body.Single definition none
  let t'4 ← Except.mapError (Gen.proj.from_create (α := α)) ((Gen.engine.Operation.create (α := α)) definition)
  let op := t'4
  let mut proj := (Gen.proj.built (α := α)) (Gen.proj.Body.Native op) definition none
  proj := ({ proj with pipeline := some ((Gen.iso19111.pipeline.Pipeline.parse (α := α)) definition) } : (Gen.proj.Proj α))
  return proj

@[nospecialize] def Gen.proj.Proj.from_str {α : Type} [Num α] (definition : String) : (Except Gen.proj.ProjCreateError (Gen.proj.Proj α)) :=
  (Gen.proj.Proj.new (α := α)) definition

@[nospecialize] def Gen.proj.Proj.has_inverse {α : Type} [Num α] (self : (Gen.proj.Proj α)) : Bool :=
  match self.body with | Gen.proj.Body.Single => false | Gen.proj.Body.Iso pipeline => Gen.proj_iso.IsoPipeline.has_inverse (α := α) pipeline | Gen.proj.Body.Native op => Gen.engine.Operation.has_inverse (α := α) op

@[nospecialize] def Gen.proj.Proj.map_f64 {α : Type} [Num α] (self : (Gen.proj.Proj α)) (x : α) (y : α) (way : Gen.proj.Direction) (report : Gen.proj.Report) : (Except Gen.proj.ProjError (α × α)) := do
  let t'1 ← Gen.proj.Proj.map_xyz (α := α) self x y (0.0 : α) way report
  let coord := t'1
  return (coord.x, coord.y)

@[nospecialize] def Gen.proj.Proj.proj_info {α : Type} [Num α] (self : (Gen.proj.Proj α)) : (Gen.proj.ProjInfo α) := Id.run do
  if (match self.body with | Gen.proj.Body.Native _ => true | _ => false) = true then
    let definition := (Gen.proj.Proj.def' (α := α) self).toOption
    let id' := definition.bind (Gen.proj_info.proj_name (α := α))
    let description := self.candidate_name.getD (Gen.proj_info.OPERATION_DESCRIPTION (α := α) : String)
    return ({ id' := id', description := some description, definition := definition, has_inverse := Gen.proj.Proj.has_inverse (α := α) self, accuracy := (-1.0 : α) } : (Gen.proj.ProjInfo α))
  let definition := (Gen.proj.Proj.def' (α := α) self).toOption
  let deferred := decide (definition = (some "unavailable until proj_trans is called"))
  let id' := if deferred = true then (some "unknown") else (definition.bind (Gen.proj_info.proj_name (α := α)))
  let description := (let t'1 := self.body; match t'1 with | Gen.proj.Body.Iso _ => (if (deferred = true) then (some "unavailable until proj_trans is called") else (match t'1 with | Gen.proj.Body.Iso pipeline => some (Gen.proj_iso.IsoPipeline.description (α := α) pipeline) | _ => some self.definition)) | _ => (match t'1 with | Gen.proj.Body.Iso pipeline => some (Gen.proj_iso.IsoPipeline.description (α := α) pipeline) | _ => some self.definition))
  return ({ id' := id', description := description, definition := definition, has_inverse := (!deferred) && (Gen.proj.Proj.has_inverse (α := α) self), accuracy := (-1.0 : α) } : (Gen.proj.ProjInfo α))

@[nospecialize] def Gen.proj.Proj.trans_batch {α : Type} [Num α] (self : (Gen.proj.Proj α)) (coords : (Array (Gen.engine.Coord α))) (direction : Gen.proj.Direction) (failed : (Array (Option Gen.engine.TransformError))) : ((Array (Gen.engine.Coord α)) × (Array (Option Gen.engine.TransformError))) := Id.run do
  let mut coords := coords
  let mut failed := failed
  match self.body with
  | Gen.proj.Body.Single =>
    for t'3 in Rs.rangeI 0 (Int.ofNat failed.size) do
      let t'6 := t'3
      failed := Rs.setIdx failed t'6 (some Gen.engine.TransformError.NoInverse)
  | Gen.proj.Body.Native operation =>
    match direction with
    | Gen.proj.Direction.Forward =>
      let (t'10, t'11) := Gen.engine.Operation.forward_batch (α := α) operation coords failed
      coords := t'10
      failed := t'11
    | Gen.proj.Direction.Inverse =>
      let (t'14, t'15) := Gen.engine.Operation.inverse_batch (α := α) operation coords failed
      coords := t'14
      failed := t'15
  | Gen.proj.Body.Iso pipeline =>
    let (t'18, t'19) := Gen.proj_iso.IsoPipeline.map_batch (α := α) pipeline coords direction failed
    coords := t'18
    failed := t'19
  return (coords, failed)

@[nospecialize] def Gen.proj.Proj.trans_coord {α : Type} [Num α] (self : (Gen.proj.Proj α)) (coord : (Gen.engine.Coord α)) (direction : Gen.proj.Direction) : (Except Gen.engine.TransformError (Gen.engine.Coord α)) :=
  match self.body with | Gen.proj.Body.Single => .error Gen.engine.TransformError.NoInverse | Gen.proj.Body.Native operation => (match direction with | Gen.proj.Direction.Forward => Gen.engine.Operation.forward (α := α) operation coord | Gen.proj.Direction.Inverse => Gen.engine.Operation.inverse (α := α) operation coord) | Gen.proj.Body.Iso pipeline => Gen.proj_iso.IsoPipeline.map (α := α) pipeline coord direction

@[nospecialize] def Gen.proj.Proj.trans_coord_logged {α : Type} [Num α] (self : (Gen.proj.Proj α)) (coord : (Gen.engine.Coord α)) (direction : Gen.proj.Direction) (log : (Array Gen.iso19111.alternatives.LogLine)) : (Except Gen.proj.raw.PairError ((Gen.engine.Coord α) × (Array Gen.iso19111.alternatives.LogLine))) := do
  let mut log := log
  match self.body with
  | Gen.proj.Body.Iso pipeline =>
    let t'4 := Gen.proj_iso.IsoPipeline.map_logged (α := α) pipeline coord direction log
    match t'4 with
    | .ok (t'2, t'3) =>
      log := t'3
    | .error _ => pure ()
    let t'5 ← Except.map (fun x => x.1) t'4
    return (t'5, log)
  | Gen.proj.Body.Native operation =>
    let done := Gen.proj.Proj.trans_coord (α := α) self coord direction
    if done.toOption.isNone = true then
      match Gen.engine.Operation.failure_message (α := α) operation coord direction with
      | some text =>
        log := log.push ((Gen.iso19111.alternatives.LogLine.error (α := α)) text)
      | _ =>
        pure ()
    let t'7 ← Except.mapError Gen.proj.raw.PairError.Step done
    return (t'7, log)
  | Gen.proj.Body.Single =>
    let t'9 ← Except.mapError Gen.proj.raw.PairError.Step (Gen.proj.Proj.trans_coord (α := α) self coord direction)
    return (t'9, log)

@[nospecialize] def Gen.proj.Proj.transform_bounds_3d {α : Type} [Num α] (self : (Gen.proj.Proj α)) (direction : Gen.proj.Direction) (min' : (Array α)) (max' : (Array α)) (densify_pts : Int) : (Except Gen.proj.ProjError ((Array α) × (Array α))) :=
  Gen.proj.Proj.bounds (α := α) self direction min' max' densify_pts Gen.proj.bounds.Dims.Three

@[nospecialize] def Gen.proj.Proj.try_from {α : Type} [Num α] (definition : String) : (Except Gen.proj.ProjCreateError (Gen.proj.Proj α)) :=
  (Gen.proj.Proj.new (α := α)) definition

@[nospecialize] def Gen.proj.ProjBuilder.proj {α : Type} [Num α] (self : (Gen.proj.ProjBuilder α)) (definition : String) : (Except Gen.proj.ProjCreateError (Gen.proj.Proj α)) :=
  ((Gen.network.with_context (α := α)) self.net (fun (_ : Unit) => (Gen.proj.Proj.new (α := α)) definition) : (Except Gen.proj.ProjCreateError (Gen.proj.Proj α)))

@[nospecialize] def Gen.proj.ProjBuilder.proj_from_operation {α : Type} [Num α] (self : (Gen.proj.ProjBuilder α)) (operation : (Gen.iso19111.model.CoordinateOperation α)) (db : (Gen.iso19111.factory.DatabaseContext α)) : (Except Gen.proj.ProjCreateError (Gen.proj.Proj α)) := do
  let t'1 ← Except.mapError (fun (error : Gen.iso19111.model.FactoryError) => Gen.proj.ProjCreateError.ProjError ((Gen.iso19111.model.FactoryError.fmt (α := α) error "").toOption.getD "")) (Gen.iso19111.model.CoordinateOperation.export_to_proj_string_with_database (α := α) operation db Gen.iso19111.pipeline.ProjLines.Single)
  let definition := t'1
  ((Gen.network.with_context (α := α)) self.net (fun (_ : Unit) => ((Gen.network.with_grids_deferred_at_creation (α := α)) (fun (_ : Unit) => (Gen.proj.Proj.new (α := α)) definition) : (Except Gen.proj.ProjCreateError (Gen.proj.Proj α)))) : (Except Gen.proj.ProjCreateError (Gen.proj.Proj α)))

end ProjModel
