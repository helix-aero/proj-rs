-- Written by formal/extract from src/iso19111/select.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.crs.s15
import ProjModel.Gen.engine.s00
import ProjModel.Gen.engine.s02
import ProjModel.Gen.grid_info.s00
import ProjModel.Gen.gridpath.s07
import ProjModel.Gen.iso19111.alternatives.s00
import ProjModel.Gen.iso19111.alternatives.s03
import ProjModel.Gen.iso19111.compound.s04
import ProjModel.Gen.iso19111.factory.s00
import ProjModel.Gen.iso19111.factory.s01
import ProjModel.Gen.iso19111.factory.s03
import ProjModel.Gen.iso19111.model.s00
import ProjModel.Gen.iso19111.model.s01
import ProjModel.Gen.iso19111.model.s02
import ProjModel.Gen.iso19111.model.s03
import ProjModel.Gen.iso19111.model.s11
import ProjModel.Gen.iso19111.pipeline.s00
import ProjModel.Gen.iso19111.pipeline.s01
import ProjModel.Gen.iso19111.select.s00
import ProjModel.Gen.iso19111.select.s01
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

@[nospecialize] def Gen.iso19111.select.CandidateFilter.keeps {α : Type} [Num α] (self : (Gen.iso19111.select.CandidateFilter α)) (operation : (Gen.iso19111.model.CoordinateOperation α)) : Bool := Id.run do
  match self.accuracy.filter (fun (limit : α) => decide (¬ Num.eq limit (0.0 : α))) with
  | some limit =>
    let accuracy := (Gen.iso19111.compound.get_accuracy (α := α)) operation
    if (accuracy < (0.0 : α)) ∨ (accuracy > limit) then
      return false
  | _ =>
    pure ()
  match self.ballpark with
  | Gen.iso19111.select.Ballpark.Allowed =>
    return true
  | Gen.iso19111.select.Ballpark.Forbidden =>
    return !(Gen.iso19111.model.CoordinateOperation.has_ballpark_transformation (α := α) operation)

@[nospecialize] def Gen.iso19111.select.Preparer.prepare {α : Type} [Num α] (self : (Gen.iso19111.select.Preparer α)) (ranked : (Array ((Gen.iso19111.model.CoordinateOperation α) × (Gen.iso19111.select.Characteristics α)))) : (Array (Gen.iso19111.alternatives.Item α)) := Id.run do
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

@[nospecialize] def Gen.iso19111.select.export_operation {α : Type} [Num α] (operation : (Gen.iso19111.model.CoordinateOperation α)) (db : (Gen.iso19111.factory.DatabaseContext α)) : (Except Gen.iso19111.model.FactoryError String) := do
  let t'1 := operation
  match t'1 with
  | Gen.iso19111.model.CoordinateOperation.Conversion conversion =>
    if (((Gen.iso19111.model.Conversion.source_crs (α := α) conversion).isSome = true) ∧ ((Gen.iso19111.model.Conversion.target_crs (α := α) conversion).isSome = true)) then
      Gen.iso19111.model.Conversion.export_pipeline (α := α) conversion Gen.iso19111.pipeline.ProjLines.Single
    else
      match t'1 with
      | Gen.iso19111.model.CoordinateOperation.Conversion conversion =>
        if ((match Gen.iso19111.model.OperationMethod.epsg_text (α := α) (Gen.iso19111.model.Conversion.method' (α := α) conversion) with | "9843" | "9844" => true | _ => false) = true) then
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
      if ((match Gen.iso19111.model.OperationMethod.epsg_text (α := α) (Gen.iso19111.model.Conversion.method' (α := α) conversion) with | "9843" | "9844" => true | _ => false) = true) then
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

@[nospecialize] def Gen.iso19111.select.geodetic_to_crs {α : Type} [Num α] (base : (Gen.iso19111.model.Crs α)) (crs : (Gen.iso19111.model.Crs α)) (db : (Gen.iso19111.factory.DatabaseContext α)) : (Except Gen.iso19111.model.FactoryError (Option (Gen.engine.Operation α))) := do
  if (match crs with | Gen.iso19111.model.Crs.Geodetic (Gen.iso19111.model.GeodeticCRS.Geocentric _) => true | _ => false) = true then
    return none
  let horizontal := match crs with | Gen.iso19111.model.Crs.Compound compound => Rs.getO (Gen.iso19111.model.CompoundCRS.components' (α := α) compound) 0 | _ => none
  let crs'1 := horizontal.getD crs
  let context := (Gen.iso19111.factory.CoordinateOperationContext.create (α := α)) db ""
  let t'2 ← Gen.iso19111.factory.CoordinateOperationFactory.create_operations (α := α) (Gen.iso19111.factory.CoordinateOperationFactory.create (α := α)) base crs'1 context
  let operations := t'2
  let t'3 ← Rs.okOr ((operations.find? (fun (operation : (Gen.iso19111.model.CoordinateOperation α)) => ((Gen.iso19111.select.grid_names (α := α)) operation).isEmpty)).or (Rs.getO operations 0)) (Gen.iso19111.model.FactoryError.Format ("no operation from the base of " ++ (Gen.iso19111.model.Crs.name (α := α) crs'1)))
  let chosen := t'3
  let t'4 ← (Gen.iso19111.select.export_operation (α := α)) chosen db
  let text := t'4
  Except.mapError (fun (error : Gen.engine.CreateError) => Gen.iso19111.model.FactoryError.Format ((Gen.engine.CreateError.fmt (α := α) error "").toOption.getD "")) (Except.map some ((Gen.engine.Operation.create (α := α)) text))

@[nospecialize] def Gen.iso19111.select.base_to_crs {α : Type} [Num α] (crs : (Gen.iso19111.model.Crs α)) (db : (Gen.iso19111.factory.DatabaseContext α)) : (Except Gen.iso19111.model.FactoryError (Option (Gen.engine.Operation α))) := do
  if (match crs with | Gen.iso19111.model.Crs.Vertical _ => true | _ => false) = true then
    return none
  let some base := (Gen.iso19111.select.reference_base (α := α)) crs
    | throw (Gen.iso19111.model.FactoryError.Format "a CRS has no geodetic base to prepare its candidates")
  (Gen.iso19111.select.geodetic_to_crs (α := α)) base crs db

@[nospecialize] def Gen.iso19111.select.geocentric_to_lon_lat {α : Type} [Num α] (crs : (Gen.iso19111.model.Crs α)) (db : (Gen.iso19111.factory.DatabaseContext α)) : (Except Gen.iso19111.model.FactoryError (Gen.engine.Operation α)) := do
  let Gen.iso19111.model.Crs.Geodetic geocentric := crs
    | throw (Gen.iso19111.model.FactoryError.Format "not a geocentric CRS")
  let t'2 ← (Gen.iso19111.model.GeographicCRS.create (α := α)) "unnamed crs" (Gen.iso19111.model.GeodeticCRS.datum (α := α) geocentric) (Gen.iso19111.model.GeodeticCRS.datum_ensemble (α := α) geocentric) ((Gen.iso19111.model.EllipsoidalCS.create_longitude_latitude (α := α)) (Gen.iso19111.model.UnitOfMeasure.degree (α := α)))
  let lon_lat := Gen.iso19111.model.Crs.Geographic t'2
  let context := (Gen.iso19111.factory.CoordinateOperationContext.create (α := α)) db ""
  let t'3 ← Gen.iso19111.factory.CoordinateOperationFactory.create_operations (α := α) (Gen.iso19111.factory.CoordinateOperationFactory.create (α := α)) crs lon_lat context
  let operations := t'3
  let t'4 := operations
  if ¬ ((t'4.size = 1)) then
    throw (Gen.iso19111.model.FactoryError.Format "no single operation from a geocentric CRS to geographic")
  let operation := Rs.idx t'4 0
  let t'5 ← (Gen.iso19111.select.export_operation (α := α)) operation db
  let text := t'5
  Except.mapError (fun (error : Gen.engine.CreateError) => Gen.iso19111.model.FactoryError.Format ((Gen.engine.CreateError.fmt (α := α) error "").toOption.getD "")) ((Gen.engine.Operation.create (α := α)) text)

@[nospecialize] def Gen.iso19111.select.rank {α : Type} [Num α] (operations : (Array (Gen.iso19111.model.CoordinateOperation α))) (db : (Gen.iso19111.factory.DatabaseContext α)) (source : (Gen.iso19111.model.Crs α)) (target : (Gen.iso19111.model.Crs α)) (availability : Gen.iso19111.factory.GridAvailabilityUse) (extents : (Gen.iso19111.factory.SortExtents α)) : (Array ((Gen.iso19111.model.CoordinateOperation α) × (Gen.iso19111.select.Characteristics α))) :=
  (let ranked := ((Gen.grid_info.with_records_untouched (α := α)) (fun (_ : Unit) => operations.map (fun (operation : (Gen.iso19111.model.CoordinateOperation α)) => (let characteristics := (Gen.iso19111.select.characteristics (α := α)) operation db source target availability Gen.iso19111.factory.AlternativeGridNames.Proj extents; (operation, characteristics)))) : (Array ((Gen.iso19111.model.CoordinateOperation α) × (Gen.iso19111.select.Characteristics α)))); (Gen.iso19111.select.sort (α := α)) ranked)

@[nospecialize] def Gen.iso19111.select.single_operation {α : Type} [Num α] (operation : (Gen.iso19111.model.CoordinateOperation α)) (characteristics : (Gen.iso19111.select.Characteristics α)) (db : (Gen.iso19111.factory.DatabaseContext α)) (source : (Gen.iso19111.model.Crs α)) (target : (Gen.iso19111.model.Crs α)) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.select.BestOperation α)) := do
  let t'1 ← (Gen.iso19111.select.proj_grids (α := α)) operation db
  let grids := t'1
  if ¬ ((grids.all (fun (grid : String) => (Gen.iso19111.select.grid_serves (α := α)) grid)) = true) then
    return Gen.iso19111.select.BestOperation.MissingGrid ((Gen.iso19111.select.missing_grid_message (α := α)) characteristics.name grids)
  if ¬ (characteristics.exportable = true) then
    throw (Gen.iso19111.model.FactoryError.Format ("best operation " ++ characteristics.name ++ " has no PROJ pipeline"))
  let t'2 ← (Gen.iso19111.select.export' (α := α)) operation source target db
  return Gen.iso19111.select.BestOperation.Pipeline t'2 ((Gen.iso19111.select.lat_or_northing_first (α := α)) target) characteristics.name (if (decide (characteristics.accuracy ≥ (0.0 : α))) then some characteristics.accuracy else none) characteristics.approx

@[nospecialize] def Gen.iso19111.select.creation_warning {α : Type} [Num α] (context : (Gen.iso19111.factory.CoordinateOperationContext α)) (source : (Gen.iso19111.model.Crs α)) (target : (Gen.iso19111.model.Crs α)) (filter : (Gen.iso19111.select.CandidateFilter α)) (db : (Gen.iso19111.factory.DatabaseContext α)) (log : Gen.iso19111.select.PipelineLog) : (Except Gen.iso19111.model.FactoryError (Bool × Gen.iso19111.select.PipelineLog)) := do
  let mut log := log
  let mut known := context
  let (t'1, t'2) := Gen.iso19111.factory.CoordinateOperationContext.set_grid_availability_use (α := α) known Gen.iso19111.factory.GridAvailabilityUse.KnownAvailable
  known := t'2
  let t'3 ← Gen.iso19111.factory.CoordinateOperationFactory.create_operations (α := α) (Gen.iso19111.factory.CoordinateOperationFactory.create (α := α)) source target known
  let known_ops := t'3.filter (fun (operation : (Gen.iso19111.model.CoordinateOperation α)) => Gen.iso19111.select.CandidateFilter.keeps (α := α) filter operation)
  let t'4 := known_ops
  if ¬ ((t'4.size = 1)) then
    return (false, log)
  let operation := Rs.idx t'4 0
  let grids := ((Gen.iso19111.select.proj_grids (α := α)) operation db).toOption.getD ((Gen.iso19111.select.grid_names (α := α)) operation)
  let on_disk := grids.all (fun (grid : String) => (Gen.gridpath.known_available (α := α)) grid)
  let instantiable := on_disk && ((Gen.iso19111.select.export' (α := α)) operation source target db).toOption.isSome
  if instantiable = true then
    return (false, log)
  log := ({ log with creation := log.creation.push ((Gen.iso19111.alternatives.LogLine.debug (α := α)) (((Gen.iso19111.select.missing_grid_message (α := α)) (Gen.iso19111.model.CoordinateOperation.name (α := α) operation) grids) ++ (Gen.iso19111.alternatives.WARN_SUFFIX (α := α) : String))) } : Gen.iso19111.select.PipelineLog)
  return (true, log)

@[nospecialize] def Gen.iso19111.select.best_operation_filtered {α : Type} [Num α] (source : String) (target : String) (only_best : Gen.iso19111.select.OnlyBest) (filter : (Gen.iso19111.select.CandidateFilter α)) (authority : String) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.select.Chosen α)) := do
  let t'1 ← Gen.iso19111.factory.DatabaseContext.create (α := α)
  let db := t'1
  let t'2 ← (Gen.iso19111.json.create_from_user_input (α := α)) ((Gen.iso19111.factory.add_type_crs_if_needed (α := α)) source) db
  let source_crs := t'2
  let t'3 ← (Gen.iso19111.json.create_from_user_input (α := α)) ((Gen.iso19111.factory.add_type_crs_if_needed (α := α)) target) db
  let target_crs := t'3
  let mut context := (Gen.iso19111.factory.CoordinateOperationContext.create (α := α)) db authority
  let (t'4, t'5) := Gen.iso19111.factory.CoordinateOperationContext.set_spatial_criterion (α := α) context Gen.iso19111.factory.SpatialCriterion.PartialIntersection
  context := t'5
  match only_best with
  | Gen.iso19111.select.OnlyBest.On =>
    let (t'7, t'8) := Gen.iso19111.factory.CoordinateOperationContext.set_grid_availability_use (α := α) context Gen.iso19111.factory.GridAvailabilityUse.KnownAvailable
    context := t'8
  | Gen.iso19111.select.OnlyBest.Discard =>
    let (t'10, t'11) := Gen.iso19111.factory.CoordinateOperationContext.set_grid_availability_use (α := α) context Gen.iso19111.factory.GridAvailabilityUse.DiscardIfMissing
    context := t'11
  | Gen.iso19111.select.OnlyBest.Off | Gen.iso19111.select.OnlyBest.Unset =>
    pure ()
  let extents := (Gen.iso19111.factory.sort_extents (α := α)) context source_crs target_crs
  let availability := match only_best with | Gen.iso19111.select.OnlyBest.On => Gen.iso19111.factory.GridAvailabilityUse.KnownAvailable | Gen.iso19111.select.OnlyBest.Off | Gen.iso19111.select.OnlyBest.Unset | Gen.iso19111.select.OnlyBest.Discard => Gen.iso19111.factory.GridAvailabilityUse.UseForSorting
  let ranked_with := (fun (context'13 : (Gen.iso19111.factory.CoordinateOperationContext α)) => (do
          let t'14 ← Gen.iso19111.factory.CoordinateOperationFactory.create_operations (α := α) (Gen.iso19111.factory.CoordinateOperationFactory.create (α := α)) source_crs target_crs context'13
          let operations := t'14.filter (fun (operation : (Gen.iso19111.model.CoordinateOperation α)) => Gen.iso19111.select.CandidateFilter.keeps (α := α) filter operation)
          let mut ranked : (Array ((Gen.iso19111.model.CoordinateOperation α) × (Gen.iso19111.select.Characteristics α))) := #[]
          for operation in operations do
            let characteristics := (Gen.iso19111.select.characteristics (α := α)) operation db source_crs target_crs availability Gen.iso19111.factory.AlternativeGridNames.Proj extents
            ranked := ranked.push (operation, characteristics)
          return (Gen.iso19111.select.sort (α := α)) ranked))
  let t'15 ← ranked_with context
  let mut ranked := t'15
  if (only_best = Gen.iso19111.select.OnlyBest.Unset) ∧ (¬ ((ranked.any (fun ((operation, characteristics) : ((Gen.iso19111.model.CoordinateOperation α) × (Gen.iso19111.select.Characteristics α))) => characteristics.grids_available && (!(Gen.iso19111.model.CoordinateOperation.has_ballpark_transformation (α := α) operation)))) = true)) then
    let mut discard := context
    let (t'16, t'17) := Gen.iso19111.factory.CoordinateOperationContext.set_grid_availability_use (α := α) discard Gen.iso19111.factory.GridAvailabilityUse.DiscardIfMissing
    discard := t'17
    let t'18 ← ranked_with discard
    let rerun := t'18
    if ¬ (rerun.isEmpty = true) then
      ranked := ranked.filter (fun ((operation, _) : ((Gen.iso19111.model.CoordinateOperation α) × (Gen.iso19111.select.Characteristics α))) => !(Gen.iso19111.model.CoordinateOperation.has_ballpark_transformation (α := α) operation))
      ranked := ranked ++ rerun
  let single_candidate := decide ((Int.ofNat ranked.size) = (1 : Int))
  let mut log : Gen.iso19111.select.PipelineLog := (default : Gen.iso19111.select.PipelineLog)
  let mut t'19 : Bool := decide (only_best = Gen.iso19111.select.OnlyBest.Unset)
  if t'19 then
    let (t'20, t'21) ← Gen.iso19111.select.creation_warning (α := α) context source_crs target_crs filter db log
    log := t'21
    t'19 := t'20
  let warned_at_creation := t'19
  let ranked_len := Int.ofNat ranked.size
  let chosen := match only_best with | Gen.iso19111.select.OnlyBest.On => Rs.getO ranked 0 | Gen.iso19111.select.OnlyBest.Off | Gen.iso19111.select.OnlyBest.Unset | Gen.iso19111.select.OnlyBest.Discard => ranked.find? (fun ((_, characteristics) : ((Gen.iso19111.model.CoordinateOperation α) × (Gen.iso19111.select.Characteristics α))) => characteristics.grids_available)
  let t'22 ← Rs.okOr chosen (Gen.iso19111.model.FactoryError.Format ("no operation from " ++ source ++ " to " ++ target))
  let (best, characteristics) := t'22
  if (ranked_len > (1 : Int)) ∧ ((warned_at_creation = true) ∨ (only_best = Gen.iso19111.select.OnlyBest.On)) then
    log := ({ log with first_use := some ((Gen.iso19111.alternatives.LogLine.debug (α := α)) ("Using coordinate operation " ++ characteristics.name)) } : Gen.iso19111.select.PipelineLog)
  let t'23 ← (Gen.iso19111.select.proj_grids (α := α)) best db
  let grids := t'23
  if ¬ ((grids.all (fun (grid : String) => (Gen.gridpath.known_available (α := α)) grid)) = true) then
    let message := (Gen.iso19111.select.missing_grid_message (α := α)) characteristics.name grids
    return ({ best := if (only_best = Gen.iso19111.select.OnlyBest.On) ∧ (single_candidate = true) then (Gen.iso19111.select.BestOperation.Refused message) else (Gen.iso19111.select.BestOperation.MissingGrid message), log := log } : (Gen.iso19111.select.Chosen α))
  if ¬ (characteristics.exportable = true) then
    throw (Gen.iso19111.model.FactoryError.Format ("best operation " ++ characteristics.name ++ " has no PROJ pipeline"))
  let t'24 ← (Gen.iso19111.select.export_operation (α := α)) best db
  let definition := t'24
  let lat_first := (Gen.iso19111.select.lat_or_northing_first (α := α)) target_crs
  return ({ best := Gen.iso19111.select.BestOperation.Pipeline definition lat_first characteristics.name (if (decide (characteristics.accuracy ≥ (0.0 : α))) then some characteristics.accuracy else none) characteristics.approx, log := log } : (Gen.iso19111.select.Chosen α))

@[nospecialize] def Gen.iso19111.select.best_pipeline_with_authority {α : Type} [Num α] (source : String) (target : String) (only_best : Gen.iso19111.select.OnlyBest) (authority : String) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.select.BestOperation α)) :=
  Except.map (fun (chosen : (Gen.iso19111.select.Chosen α)) => chosen.best) ((Gen.iso19111.select.best_operation_filtered (α := α)) source target only_best (Gen.iso19111.select.CandidateFilter.NONE (α := α) : (Gen.iso19111.select.CandidateFilter α)) authority)

@[nospecialize] def Gen.iso19111.select.best_pipeline_with {α : Type} [Num α] (source : String) (target : String) (only_best : Gen.iso19111.select.OnlyBest) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.select.BestOperation α)) :=
  (Gen.iso19111.select.best_pipeline_with_authority (α := α)) source target only_best ""

@[nospecialize] def Gen.iso19111.select.best_pipeline {α : Type} [Num α] (source : String) (target : String) : (Except Gen.iso19111.model.FactoryError (String × Bool)) := do
  let t'1 ← (Gen.iso19111.select.best_pipeline_with (α := α)) source target Gen.iso19111.select.OnlyBest.Off
  match t'1 with
  | Gen.iso19111.select.BestOperation.Pipeline definition lat_or_northing_first _ _ _ =>
    return (definition, lat_or_northing_first)
  | Gen.iso19111.select.BestOperation.MissingGrid message | Gen.iso19111.select.BestOperation.Refused message =>
    throw (Gen.iso19111.model.FactoryError.Format message)

@[nospecialize] def Gen.iso19111.select.best_pipeline_filtered_with_authority {α : Type} [Num α] (source : String) (target : String) (only_best : Gen.iso19111.select.OnlyBest) (filter : (Gen.iso19111.select.CandidateFilter α)) (authority : String) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.select.BestOperation α)) :=
  Except.map (fun (chosen : (Gen.iso19111.select.Chosen α)) => chosen.best) ((Gen.iso19111.select.best_operation_filtered (α := α)) source target only_best filter authority)

@[nospecialize] def Gen.iso19111.select.best_pipeline_filtered {α : Type} [Num α] (source : String) (target : String) (only_best : Gen.iso19111.select.OnlyBest) (filter : (Gen.iso19111.select.CandidateFilter α)) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.select.BestOperation α)) :=
  (Gen.iso19111.select.best_pipeline_filtered_with_authority (α := α)) source target only_best filter ""

@[nospecialize] def Gen.iso19111.select.best_pipeline_logged_with_authority {α : Type} [Num α] (source : String) (target : String) (only_best : Gen.iso19111.select.OnlyBest) (filter : (Gen.iso19111.select.CandidateFilter α)) (authority : String) : (Except Gen.iso19111.model.FactoryError ((Gen.iso19111.select.BestOperation α) × Gen.iso19111.select.PipelineLog)) :=
  Except.map (fun (chosen : (Gen.iso19111.select.Chosen α)) => (chosen.best, chosen.log)) ((Gen.iso19111.select.best_operation_filtered (α := α)) source target only_best filter authority)

@[nospecialize] def Gen.iso19111.select.best_pipeline_logged {α : Type} [Num α] (source : String) (target : String) (only_best : Gen.iso19111.select.OnlyBest) (filter : (Gen.iso19111.select.CandidateFilter α)) : (Except Gen.iso19111.model.FactoryError ((Gen.iso19111.select.BestOperation α) × Gen.iso19111.select.PipelineLog)) :=
  (Gen.iso19111.select.best_pipeline_logged_with_authority (α := α)) source target only_best filter ""

@[nospecialize] def Gen.iso19111.select.same_datum_noop {α : Type} [Num α] (source : String) (target : String) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.select.ExactChoice α)) := do
  let t'1 ← Gen.iso19111.factory.DatabaseContext.create (α := α)
  let db := t'1
  let t'2 ← (Gen.iso19111.json.create_from_user_input (α := α)) ((Gen.iso19111.factory.add_type_crs_if_needed (α := α)) source) db
  let source_crs := t'2
  let t'3 ← (Gen.iso19111.json.create_from_user_input (α := α)) ((Gen.iso19111.factory.add_type_crs_if_needed (α := α)) target) db
  let target_crs := t'3
  let t'4 ← Rs.okOr ((Gen.iso19111.compound.null_offset (α := α)) source_crs target_crs) (Gen.iso19111.model.FactoryError.Format ("no null offset from " ++ source ++ " to " ++ target))
  let operation := t'4
  let t'5 ← (Gen.iso19111.select.export_operation (α := α)) operation db
  let definition := t'5
  return ({ definition := definition, operation := operation, source := source_crs, target := target_crs } : (Gen.iso19111.select.ExactChoice α))

end ProjModel
