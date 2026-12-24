-- Written by formal/extract from src/iso19111/select.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.grid_info.s00
import ProjModel.Gen.gridpath.s07
import ProjModel.Gen.iso19111.alternatives.s00
import ProjModel.Gen.iso19111.alternatives.s03
import ProjModel.Gen.iso19111.compound.s05
import ProjModel.Gen.iso19111.factory.s00
import ProjModel.Gen.iso19111.factory.s01
import ProjModel.Gen.iso19111.factory.s02
import ProjModel.Gen.iso19111.factory.s03
import ProjModel.Gen.iso19111.model.s00
import ProjModel.Gen.iso19111.model.s01
import ProjModel.Gen.iso19111.model.s11
import ProjModel.Gen.iso19111.pipeline.s00
import ProjModel.Gen.iso19111.pipeline.s01
import ProjModel.Gen.iso19111.projstring.s04
import ProjModel.Gen.iso19111.select.s00
import ProjModel.Gen.iso19111.select.s02
import ProjModel.Gen.iso19111.select.s03
import ProjModel.Gen.iso19111.select.s04
import ProjModel.Gen.iso19111.select.s08
import ProjModel.Gen.iso19111.suggest.s00
import ProjModel.Gen.iso19111.suggest.s02
import ProjModel.Gen.iso19111.transform_export.s03

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

def Gen.iso19111.select.export' {α : Type} [Num α] (operation : (Gen.iso19111.model.CoordinateOperation α)) (source : (Gen.iso19111.model.Crs α)) (target : (Gen.iso19111.model.Crs α)) (db : (Gen.iso19111.factory.DatabaseContext α)) : (Except Gen.iso19111.model.FactoryError String) := do
  let t'1 := operation
  match t'1 with
  | Gen.iso19111.model.CoordinateOperation.Transformation _ | Gen.iso19111.model.CoordinateOperation.Concatenated _ =>
    Gen.iso19111.model.CoordinateOperation.export_to_proj_string_with_database (α := α) operation db Gen.iso19111.pipeline.ProjLines.Single
  | Gen.iso19111.model.CoordinateOperation.Conversion conversion =>
    if (((Gen.iso19111.model.Conversion.source_crs (α := α) conversion).isSome = true) ∧ ((Gen.iso19111.model.Conversion.target_crs (α := α) conversion).isSome = true)) then
      Gen.iso19111.model.Conversion.export_pipeline (α := α) conversion Gen.iso19111.pipeline.ProjLines.Single
    else
      match t'1 with
      | Gen.iso19111.model.CoordinateOperation.Conversion conversion =>
        if ((match Gen.iso19111.model.OperationMethod.code' (α := α) (Gen.iso19111.model.Conversion.method' (α := α) conversion) with | "9843" | "9844" => true | _ => false) = true) then
          let mut formatter : Gen.iso19111.pipeline.PipelineFormatter := (default : Gen.iso19111.pipeline.PipelineFormatter)
          if conversion.inverted = true then
            let t'6 := Gen.iso19111.pipeline.PipelineFormatter.start_inversion (α := α) formatter
            formatter := t'6
          let t'8 ← Gen.iso19111.transform_export.axis_order_reversal (α := α) (some source) (some target) formatter
          formatter := t'8
          if conversion.inverted = true then
            let t'10 := Gen.iso19111.pipeline.PipelineFormatter.stop_inversion (α := α) formatter
            formatter := t'10
          return Gen.iso19111.pipeline.PipelineFormatter.finish (α := α) formatter Gen.iso19111.pipeline.ProjLines.Single
        else
          match t'1 with
          | Gen.iso19111.model.CoordinateOperation.Conversion conversion =>
            if (conversion.inverted = true) then
              throw (Gen.iso19111.model.FactoryError.Format ("inverse conversion " ++ (Gen.iso19111.model.Conversion.name (α := α) conversion) ++ " has no PROJ string in this crate"))
            else
              match t'1 with
              | Gen.iso19111.model.CoordinateOperation.Conversion _ =>
                (Gen.iso19111.projstring.operation_proj_string (α := α)) source target
              | _ =>
                throw default
          | _ =>
            match t'1 with
            | Gen.iso19111.model.CoordinateOperation.Conversion _ =>
              (Gen.iso19111.projstring.operation_proj_string (α := α)) source target
            | _ =>
              throw default
      | _ =>
        match t'1 with
        | Gen.iso19111.model.CoordinateOperation.Conversion conversion =>
          if (conversion.inverted = true) then
            throw (Gen.iso19111.model.FactoryError.Format ("inverse conversion " ++ (Gen.iso19111.model.Conversion.name (α := α) conversion) ++ " has no PROJ string in this crate"))
          else
            match t'1 with
            | Gen.iso19111.model.CoordinateOperation.Conversion _ =>
              (Gen.iso19111.projstring.operation_proj_string (α := α)) source target
            | _ =>
              throw default
        | _ =>
          match t'1 with
          | Gen.iso19111.model.CoordinateOperation.Conversion _ =>
            (Gen.iso19111.projstring.operation_proj_string (α := α)) source target
          | _ =>
            throw default
  | _ =>
    match t'1 with
    | Gen.iso19111.model.CoordinateOperation.Conversion conversion =>
      if ((match Gen.iso19111.model.OperationMethod.code' (α := α) (Gen.iso19111.model.Conversion.method' (α := α) conversion) with | "9843" | "9844" => true | _ => false) = true) then
        let mut formatter : Gen.iso19111.pipeline.PipelineFormatter := (default : Gen.iso19111.pipeline.PipelineFormatter)
        if conversion.inverted = true then
          let t'19 := Gen.iso19111.pipeline.PipelineFormatter.start_inversion (α := α) formatter
          formatter := t'19
        let t'21 ← Gen.iso19111.transform_export.axis_order_reversal (α := α) (some source) (some target) formatter
        formatter := t'21
        if conversion.inverted = true then
          let t'23 := Gen.iso19111.pipeline.PipelineFormatter.stop_inversion (α := α) formatter
          formatter := t'23
        return Gen.iso19111.pipeline.PipelineFormatter.finish (α := α) formatter Gen.iso19111.pipeline.ProjLines.Single
      else
        match t'1 with
        | Gen.iso19111.model.CoordinateOperation.Conversion conversion =>
          if (conversion.inverted = true) then
            throw (Gen.iso19111.model.FactoryError.Format ("inverse conversion " ++ (Gen.iso19111.model.Conversion.name (α := α) conversion) ++ " has no PROJ string in this crate"))
          else
            match t'1 with
            | Gen.iso19111.model.CoordinateOperation.Conversion _ =>
              (Gen.iso19111.projstring.operation_proj_string (α := α)) source target
            | _ =>
              throw default
        | _ =>
          match t'1 with
          | Gen.iso19111.model.CoordinateOperation.Conversion _ =>
            (Gen.iso19111.projstring.operation_proj_string (α := α)) source target
          | _ =>
            throw default
    | _ =>
      match t'1 with
      | Gen.iso19111.model.CoordinateOperation.Conversion conversion =>
        if (conversion.inverted = true) then
          throw (Gen.iso19111.model.FactoryError.Format ("inverse conversion " ++ (Gen.iso19111.model.Conversion.name (α := α) conversion) ++ " has no PROJ string in this crate"))
        else
          match t'1 with
          | Gen.iso19111.model.CoordinateOperation.Conversion _ =>
            (Gen.iso19111.projstring.operation_proj_string (α := α)) source target
          | _ =>
            throw default
      | _ =>
        match t'1 with
        | Gen.iso19111.model.CoordinateOperation.Conversion _ =>
          (Gen.iso19111.projstring.operation_proj_string (α := α)) source target
        | _ =>
          throw default

def Gen.iso19111.select.characteristics {α : Type} [Num α] (operation : (Gen.iso19111.model.CoordinateOperation α)) (db : (Gen.iso19111.factory.DatabaseContext α)) (source : (Gen.iso19111.model.Crs α)) (target : (Gen.iso19111.model.Crs α)) (availability : Gen.iso19111.factory.GridAvailabilityUse) (names : Gen.iso19111.factory.AlternativeGridNames) (extents : (Gen.iso19111.factory.SortExtents α)) : (Gen.iso19111.select.Characteristics α) :=
  (let name := Gen.iso19111.model.CoordinateOperation.name (α := α) operation; let text := (Gen.iso19111.select.export' (α := α)) operation source target db; let (exportable, proj_step_count, xyz_gridshift) := match text with | .ok text'1 => (let xyz := Rs.contains text'1 (Rs.pStr "+proj=xyzgridshift"); let steps := if xyz = true then (0 : Int) else ((Gen.iso19111.select.proj_steps (α := α)) text'1); (true, steps, xyz)) | .error _ => (false, (0 : Int), false); let grids := (Gen.iso19111.select.grid_names (α := α)) operation; let descriptions := (Gen.iso19111.select.sort_grids (α := α)) operation db availability names; let grids_available := (decide (availability ≠ Gen.iso19111.factory.GridAvailabilityUse.UseForSorting)) || (descriptions.all (fun (grid : Gen.iso19111.factory.GridDescription) => grid.info.available)); let grids_known := descriptions.all (fun (grid : Gen.iso19111.factory.GridDescription) => ((!grid.info.package_name.isEmpty) || ((!grid.info.url.isEmpty) && grid.info.open_license)) || grid.info.available); let op_box := ((Gen.iso19111.factory.operation_extent (α := α)) operation).bind (fun (extent : (Gen.iso19111.model.ObjectDomain α)) => Gen.iso19111.model.ObjectDomain.bounding_box (α := α) extent); let area := (Gen.iso19111.select.pseudo_area_of (α := α)) op_box extents; let accuracy := (Gen.iso19111.compound.get_accuracy (α := α)) operation; let etrs_pair := (Gen.iso19111.select.etrs_pair (α := α)) operation; ({ area := area, accuracy := accuracy, exportable := exportable, has_grids := !grids.isEmpty, grids_available := grids_available, grids_known := grids_known, step_count := (Gen.iso19111.select.step_count (α := α)) operation, proj_step_count := proj_step_count, approx := Gen.iso19111.model.CoordinateOperation.has_ballpark_transformation (α := α) operation, ballpark_vertical := Rs.contains name (Rs.pStr (Gen.iso19111.select.BALLPARK_VERTICAL_TRANSFORMATION (α := α) : String)), null := (Gen.iso19111.select.is_null_transformation (α := α)) name, xyz_gridshift := xyz_gridshift, etrs_pair := etrs_pair, uses_etrf2000 := Rs.contains name (Rs.pStr "ETRF2000"), uses_etrs89_generic := Rs.contains name (Rs.pStr "ETRS89 to ETRS89-"), name := name } : (Gen.iso19111.select.Characteristics α)))

def Gen.iso19111.select.sort_candidates {α : Type} [Num α] (operations : (Array (Gen.iso19111.model.CoordinateOperation α))) (db : (Gen.iso19111.factory.DatabaseContext α)) (source : (Gen.iso19111.model.Crs α)) (target : (Gen.iso19111.model.Crs α)) (availability : Gen.iso19111.factory.GridAvailabilityUse) (names : Gen.iso19111.factory.AlternativeGridNames) (extents : (Gen.iso19111.factory.SortExtents α)) : (Array (Gen.iso19111.model.CoordinateOperation α)) :=
  (let ranked := operations.map (fun (operation : (Gen.iso19111.model.CoordinateOperation α)) => (let characteristics := (Gen.iso19111.select.characteristics (α := α)) operation db source target availability names extents; (operation, characteristics))); ((Gen.iso19111.select.sort (α := α)) ranked).map (fun ((operation, _) : ((Gen.iso19111.model.CoordinateOperation α) × (Gen.iso19111.select.Characteristics α))) => operation))

def Gen.iso19111.select.Preparer.prepare {α : Type} [Num α] (self : (Gen.iso19111.select.Preparer α)) (ranked : (Array ((Gen.iso19111.model.CoordinateOperation α) × (Gen.iso19111.select.Characteristics α)))) : (Array (Gen.iso19111.alternatives.Item α)) := Id.run do
  let mut items : (Array (Gen.iso19111.alternatives.Item α)) := #[]
  for (operation, characteristics) in ranked do
    let (area, (west, south, east, north)) := (Gen.iso19111.suggest.area_of_use (α := α)) operation
    let pieces := if west ≤ east then #[(west, east)] else #[(west, (180.0 : α)), ((-180.0 : α), east)]
    let grids := ((Gen.iso19111.select.proj_grids (α := α)) operation self.db).toOption.getD ((Gen.iso19111.select.grid_names (α := α)) operation)
    let instantiable := characteristics.exportable && (grids.all (fun (grid : String) => ((Gen.gridpath.known_available (α := α)) grid) || (self.optional_grids_serve && (Rs.startsWith grid (Rs.pChar '@')))))
    let definition := ((Gen.iso19111.select.export' (α := α)) operation self.source self.target self.db).toOption
    for (piece_west, piece_east) in pieces do
      let source_box := if self.geocentric = true then (some ({ min_x := piece_west, min_y := south, max_x := piece_east, max_y := north } : (Gen.iso19111.alternatives.Bounds α))) else ((Gen.iso19111.select.reproject_box (α := α)) self.source_to_crs piece_west south piece_east north)
      let some target_bounds := (Gen.iso19111.select.reproject_box (α := α)) self.target_to_crs piece_west south piece_east north
        | continue
      let some bounds := source_box
        | continue
      let w := Rs.toRadians piece_west
      let e := Rs.toRadians piece_east
      items := items.push ({ name := characteristics.name, iso := operation, operation := none, definition := definition, instantiable := instantiable, grid_free := ((Gen.iso19111.select.grid_names (α := α)) operation).isEmpty, grid_message := (Gen.iso19111.select.missing_grid_message (α := α)) characteristics.name grids, bounds := bounds, pseudo_area := (e - w) * ((Num.sin (Rs.toRadians north)) - (Num.sin (Rs.toRadians south))), accuracy := characteristics.accuracy, offshore := Rs.contains area (Rs.pStr "- offshore"), unknown_area := area.isEmpty || (decide (area = "unknown")), priority := (Gen.iso19111.suggest.priority_operation (α := α)) characteristics.name, lon_lat_degree := self.source_order.lon_lat, lat_lon_degree := self.source_order.lat_lon, target_bounds := target_bounds, target_lon_lat_degree := self.target_order.lon_lat, target_lat_lon_degree := self.target_order.lat_lon, approximate := characteristics.approx } : (Gen.iso19111.alternatives.Item α))
  return items

def Gen.iso19111.select.export_operation {α : Type} [Num α] (operation : (Gen.iso19111.model.CoordinateOperation α)) (db : (Gen.iso19111.factory.DatabaseContext α)) : (Except Gen.iso19111.model.FactoryError String) := do
  let t'1 := operation
  match t'1 with
  | Gen.iso19111.model.CoordinateOperation.Conversion conversion =>
    if (((Gen.iso19111.model.Conversion.source_crs (α := α) conversion).isSome = true) ∧ ((Gen.iso19111.model.Conversion.target_crs (α := α) conversion).isSome = true)) then
      Gen.iso19111.model.Conversion.export_pipeline (α := α) conversion Gen.iso19111.pipeline.ProjLines.Single
    else
      match t'1 with
      | Gen.iso19111.model.CoordinateOperation.Conversion conversion =>
        if ((match Gen.iso19111.model.OperationMethod.code' (α := α) (Gen.iso19111.model.Conversion.method' (α := α) conversion) with | "9843" | "9844" => true | _ => false) = true) then
          let mut formatter : Gen.iso19111.pipeline.PipelineFormatter := (default : Gen.iso19111.pipeline.PipelineFormatter)
          let t'5 ← Gen.iso19111.transform_export.axis_order_reversal (α := α) none none formatter
          formatter := t'5
          return Gen.iso19111.pipeline.PipelineFormatter.finish (α := α) formatter Gen.iso19111.pipeline.ProjLines.Single
        else
          match t'1 with
          | Gen.iso19111.model.CoordinateOperation.Conversion conversion =>
            throw (Gen.iso19111.model.FactoryError.Format ("conversion " ++ (Gen.iso19111.model.Conversion.name (α := α) conversion) ++ " has no CRS pair"))
          | _ =>
            Gen.iso19111.model.CoordinateOperation.export_to_proj_string_with_database (α := α) operation db Gen.iso19111.pipeline.ProjLines.Single
      | _ =>
        match t'1 with
        | Gen.iso19111.model.CoordinateOperation.Conversion conversion =>
          throw (Gen.iso19111.model.FactoryError.Format ("conversion " ++ (Gen.iso19111.model.Conversion.name (α := α) conversion) ++ " has no CRS pair"))
        | _ =>
          Gen.iso19111.model.CoordinateOperation.export_to_proj_string_with_database (α := α) operation db Gen.iso19111.pipeline.ProjLines.Single
  | _ =>
    match t'1 with
    | Gen.iso19111.model.CoordinateOperation.Conversion conversion =>
      if ((match Gen.iso19111.model.OperationMethod.code' (α := α) (Gen.iso19111.model.Conversion.method' (α := α) conversion) with | "9843" | "9844" => true | _ => false) = true) then
        let mut formatter : Gen.iso19111.pipeline.PipelineFormatter := (default : Gen.iso19111.pipeline.PipelineFormatter)
        let t'12 ← Gen.iso19111.transform_export.axis_order_reversal (α := α) none none formatter
        formatter := t'12
        return Gen.iso19111.pipeline.PipelineFormatter.finish (α := α) formatter Gen.iso19111.pipeline.ProjLines.Single
      else
        match t'1 with
        | Gen.iso19111.model.CoordinateOperation.Conversion conversion =>
          throw (Gen.iso19111.model.FactoryError.Format ("conversion " ++ (Gen.iso19111.model.Conversion.name (α := α) conversion) ++ " has no CRS pair"))
        | _ =>
          Gen.iso19111.model.CoordinateOperation.export_to_proj_string_with_database (α := α) operation db Gen.iso19111.pipeline.ProjLines.Single
    | _ =>
      match t'1 with
      | Gen.iso19111.model.CoordinateOperation.Conversion conversion =>
        throw (Gen.iso19111.model.FactoryError.Format ("conversion " ++ (Gen.iso19111.model.Conversion.name (α := α) conversion) ++ " has no CRS pair"))
      | _ =>
        Gen.iso19111.model.CoordinateOperation.export_to_proj_string_with_database (α := α) operation db Gen.iso19111.pipeline.ProjLines.Single

def Gen.iso19111.select.rank {α : Type} [Num α] (operations : (Array (Gen.iso19111.model.CoordinateOperation α))) (db : (Gen.iso19111.factory.DatabaseContext α)) (source : (Gen.iso19111.model.Crs α)) (target : (Gen.iso19111.model.Crs α)) (availability : Gen.iso19111.factory.GridAvailabilityUse) (extents : (Gen.iso19111.factory.SortExtents α)) : (Array ((Gen.iso19111.model.CoordinateOperation α) × (Gen.iso19111.select.Characteristics α))) :=
  (let ranked := ((Gen.grid_info.with_records_untouched (α := α)) (fun (_ : Unit) => operations.map (fun (operation : (Gen.iso19111.model.CoordinateOperation α)) => (let characteristics := (Gen.iso19111.select.characteristics (α := α)) operation db source target availability Gen.iso19111.factory.AlternativeGridNames.Proj extents; (operation, characteristics)))) : (Array ((Gen.iso19111.model.CoordinateOperation α) × (Gen.iso19111.select.Characteristics α)))); (Gen.iso19111.select.sort (α := α)) ranked)

def Gen.iso19111.select.single_operation {α : Type} [Num α] (operation : (Gen.iso19111.model.CoordinateOperation α)) (characteristics : (Gen.iso19111.select.Characteristics α)) (db : (Gen.iso19111.factory.DatabaseContext α)) (source : (Gen.iso19111.model.Crs α)) (target : (Gen.iso19111.model.Crs α)) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.select.BestOperation α)) := do
  let t'1 ← (Gen.iso19111.select.proj_grids (α := α)) operation db
  let grids := t'1
  if ¬ ((grids.all (fun (grid : String) => (Gen.iso19111.select.grid_serves (α := α)) grid)) = true) then
    return Gen.iso19111.select.BestOperation.MissingGrid ((Gen.iso19111.select.missing_grid_message (α := α)) characteristics.name grids)
  if ¬ (characteristics.exportable = true) then
    throw (Gen.iso19111.model.FactoryError.Format ("best operation " ++ characteristics.name ++ " has no PROJ pipeline"))
  let t'2 ← (Gen.iso19111.select.export' (α := α)) operation source target db
  return Gen.iso19111.select.BestOperation.Pipeline t'2 ((Gen.iso19111.select.lat_or_northing_first (α := α)) target) characteristics.name (if (decide (characteristics.accuracy ≥ (0.0 : α))) then some characteristics.accuracy else none) characteristics.approx

end ProjModel
