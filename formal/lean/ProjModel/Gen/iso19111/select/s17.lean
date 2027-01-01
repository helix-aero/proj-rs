-- Written by formal/extract from src/iso19111/select.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.context.s01
import ProjModel.Gen.crs.s15
import ProjModel.Gen.engine.s02
import ProjModel.Gen.gridpath.s07
import ProjModel.Gen.iso19111.alternatives.s00
import ProjModel.Gen.iso19111.alternatives.s03
import ProjModel.Gen.iso19111.factory.s00
import ProjModel.Gen.iso19111.factory.s03
import ProjModel.Gen.iso19111.factory.s16
import ProjModel.Gen.iso19111.json.s00
import ProjModel.Gen.iso19111.model.s00
import ProjModel.Gen.iso19111.model.s01
import ProjModel.Gen.iso19111.select.s00
import ProjModel.Gen.iso19111.select.s01
import ProjModel.Gen.iso19111.select.s02
import ProjModel.Gen.iso19111.select.s03
import ProjModel.Gen.iso19111.select.s04
import ProjModel.Gen.iso19111.select.s08
import ProjModel.Gen.iso19111.select.s16
import ProjModel.Gen.network.s04

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.iso19111.select.select_alternatives_for_crs {α : Type} [Num α] (db : (Gen.iso19111.factory.DatabaseContext α)) (source_crs : (Gen.iso19111.model.Crs α)) (target_crs : (Gen.iso19111.model.Crs α)) (labels : (String × String)) (request : (Gen.iso19111.select.SelectionRequest α)) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.select.Selection α)) := do
  let (source, target) := labels
  let { policy := policy, filter := filter, authority := authority, area := area, epochs := (source_epoch, target_epoch) } := request
  let mut context := (Gen.iso19111.factory.CoordinateOperationContext.create (α := α)) db authority
  let (t'1, t'2) := Gen.iso19111.factory.CoordinateOperationContext.set_spatial_criterion (α := α) context Gen.iso19111.factory.SpatialCriterion.PartialIntersection
  context := t'2
  let (t'3, t'4) := Gen.iso19111.factory.CoordinateOperationContext.set_area_of_interest (α := α) context area
  context := t'4
  let grids := Gen.network.active_or_environment (α := α)
  let (t'6, t'7) := Gen.iso19111.factory.CoordinateOperationContext.set_grid_availability_use (α := α) context (let t'5 := policy; match t'5 with | Gen.iso19111.alternatives.BestPolicy.Discard => (if (¬ (grids.enabled = true)) then Gen.iso19111.factory.GridAvailabilityUse.DiscardIfMissing else (match t'5 with | Gen.iso19111.alternatives.BestPolicy.Discard | Gen.iso19111.alternatives.BestPolicy.Warn | Gen.iso19111.alternatives.BestPolicy.Error => Gen.iso19111.factory.GridAvailabilityUse.KnownAvailable | _ => default)) | _ => (match t'5 with | Gen.iso19111.alternatives.BestPolicy.Discard | Gen.iso19111.alternatives.BestPolicy.Warn | Gen.iso19111.alternatives.BestPolicy.Error => Gen.iso19111.factory.GridAvailabilityUse.KnownAvailable | _ => default))
  context := t'7
  let t'8 ← Gen.iso19111.factory.CoordinateOperationFactory.create_operations_at_epochs (α := α) (Gen.iso19111.factory.CoordinateOperationFactory.create (α := α)) source_crs source_epoch target_crs target_epoch context
  let operations := t'8.filter (fun (operation : (Gen.iso19111.model.CoordinateOperation α)) => Gen.iso19111.select.CandidateFilter.keeps (α := α) filter operation)
  let extents := (Gen.iso19111.factory.sort_extents (α := α)) context source_crs target_crs
  let network := grids.enabled
  let discards := (decide (policy = Gen.iso19111.alternatives.BestPolicy.Discard)) && (!network)
  let availability := if discards = true then Gen.iso19111.factory.GridAvailabilityUse.UseForSorting else Gen.iso19111.factory.GridAvailabilityUse.KnownAvailable
  let ranked := (Gen.iso19111.select.rank (α := α)) operations db source_crs target_crs availability extents
  let ranked'9 := if discards = true then ((Gen.iso19111.select.discard_missing (α := α)) ranked) else ranked
  let engineering_end := ((Gen.iso19111.select.is_engineering (α := α)) source_crs) || ((Gen.iso19111.select.is_engineering (α := α)) target_crs)
  let ranked'10 := if engineering_end = true then ((Gen.iso19111.select.first_instantiable (α := α)) ranked'9 policy db) else ranked'9
  let mut creation_warning : (Option Gen.iso19111.alternatives.LogLine) := none
  let t'11 := ranked'10
  let part__12 := t'11
  if ((part__12.size = 1)) then
    let operation := (Rs.idx part__12 0).1
    let characteristics := (Rs.idx part__12 0).2
    let grids'13 := ((Gen.iso19111.select.proj_grids (α := α)) operation db).toOption.getD ((Gen.iso19111.select.grid_names (α := α)) operation)
    let instantiable := characteristics.exportable && (grids'13.all (fun (grid : String) => (Gen.iso19111.select.grid_serves (α := α)) grid))
    if (((policy ≠ Gen.iso19111.alternatives.BestPolicy.Warn) ∨ (network = true)) ∨ (instantiable = true)) ∨ (engineering_end = true) then
      let t'14 ← (Gen.iso19111.select.single_operation (α := α)) operation characteristics db source_crs target_crs
      let best := t'14
      return Gen.iso19111.select.Selection.Single best
    creation_warning := some ((Gen.iso19111.alternatives.LogLine.debug (α := α)) (((Gen.iso19111.select.missing_grid_message (α := α)) (Gen.iso19111.model.CoordinateOperation.name (α := α) operation) grids'13) ++ (Gen.iso19111.alternatives.WARN_SUFFIX (α := α) : String)))
  else
    match t'11 with
    | _ =>
      pure ()
  if ranked'10.isEmpty = true then
    throw (Gen.iso19111.model.FactoryError.Format ("no operation from " ++ source ++ " to " ++ target))
  let t'16 ← (Gen.iso19111.select.base_to_crs (α := α)) source_crs db
  let source_to_crs := t'16
  let t'17 ← (Gen.iso19111.select.base_to_crs (α := α)) target_crs db
  let target_to_crs := t'17
  let geocentric := match source_crs with | Gen.iso19111.model.Crs.Geodetic (Gen.iso19111.model.GeodeticCRS.Geocentric _) => true | _ => false
  let mut t'18 : (Option (Gen.engine.Operation α)) := default
  if geocentric = true then
    let t'19 ← (Gen.iso19111.select.geocentric_to_lon_lat (α := α)) source_crs db
    t'18 := some t'19
  else
    t'18 := none
  let to_lon_lat := t'18
  let (source_lon_lat, source_lat_lon) := (Gen.iso19111.select.degree_order (α := α)) source_crs
  let (target_lon_lat, target_lat_lon) := (Gen.iso19111.select.degree_order (α := α)) target_crs
  let preparer := ({ db := db, source := source_crs, target := target_crs, source_to_crs := source_to_crs, target_to_crs := target_to_crs, geocentric := geocentric, source_order := ({ lon_lat := source_lon_lat, lat_lon := source_lat_lon } : Gen.iso19111.alternatives.DegreeOrder), target_order := ({ lon_lat := target_lon_lat, lat_lon := target_lat_lon } : Gen.iso19111.alternatives.DegreeOrder), optional_grids_serve := true } : (Gen.iso19111.select.Preparer α))
  let mut prepared := Gen.iso19111.select.Preparer.prepare (α := α) preparer ranked'10
  if ((policy ≠ Gen.iso19111.alternatives.BestPolicy.Discard) ∧ (¬ (network = true))) ∧ (¬ ((prepared.any (fun (item : (Gen.iso19111.alternatives.Item α)) => (!item.approximate) && item.instantiable)) = true)) then
    let mut discard_context := context
    let (t'20, t'21) := Gen.iso19111.factory.CoordinateOperationContext.set_grid_availability_use (α := α) discard_context Gen.iso19111.factory.GridAvailabilityUse.DiscardIfMissing
    discard_context := t'21
    let discard_ops : (Array (Gen.iso19111.model.CoordinateOperation α)) := ((Gen.iso19111.factory.CoordinateOperationFactory.create_operations_at_epochs (α := α) (Gen.iso19111.factory.CoordinateOperationFactory.create (α := α)) source_crs source_epoch target_crs target_epoch discard_context).toOption.getD default).filter (fun (operation : (Gen.iso19111.model.CoordinateOperation α)) => Gen.iso19111.select.CandidateFilter.keeps (α := α) filter operation)
    let discarded := (Gen.iso19111.select.discard_missing (α := α)) ((Gen.iso19111.select.rank (α := α)) discard_ops db source_crs target_crs Gen.iso19111.factory.GridAvailabilityUse.UseForSorting extents)
    let mut kept := prepared.filter (fun (item : (Gen.iso19111.alternatives.Item α)) => !item.approximate)
    kept := kept ++ (Gen.iso19111.select.Preparer.prepare (α := α) preparer discarded)
    prepared := kept
  match Int.ofNat prepared.size with
  | 0 =>
    throw (Gen.iso19111.model.FactoryError.Format ("no operation from " ++ source ++ " to " ++ target))
  | 1 =>
    let item := Rs.idx prepared (0 : Int)
    let mut t'24 : (Gen.iso19111.select.BestOperation α) := default
    let t'25 := item.definition
    if (¬ (item.instantiable = true)) then
      t'24 := Gen.iso19111.select.BestOperation.MissingGrid item.grid_message
    else
      match t'25 with
      | some definition =>
        t'24 := Gen.iso19111.select.BestOperation.Pipeline definition ((Gen.iso19111.select.lat_or_northing_first (α := α)) target_crs) item.name (if (decide (item.accuracy ≥ (0.0 : α))) then some item.accuracy else none) item.approximate
      | none =>
        throw (Gen.iso19111.model.FactoryError.Format "best operation has no PROJ pipeline")
      | _ =>
        throw default
    let best := t'24
    return Gen.iso19111.select.Selection.Single best
  | _ =>
    let source_axes := match to_lon_lat with | some operation => Gen.iso19111.alternatives.SourceAxes.Geocentric operation | none => Gen.iso19111.alternatives.SourceAxes.Plain
    let first_axis := if ((Gen.iso19111.select.lat_or_northing_first (α := α)) target_crs) = true then Gen.iso19111.alternatives.FirstAxis.LatitudeOrNorthing else Gen.iso19111.alternatives.FirstAxis.Other
    let alternatives := (Gen.iso19111.alternatives.Alternatives.new (α := α)) prepared (some grids) policy source_axes Gen.iso19111.alternatives.SourceAxes.Plain first_axis
    return Gen.iso19111.select.Selection.Several (match creation_warning with | some line => Gen.iso19111.alternatives.Alternatives.warned_at_creation (α := α) alternatives line | none => alternatives)

@[nospecialize] def Gen.iso19111.select.facade_candidates {α : Type} [Num α] (source : String) (target : String) (request : (Gen.iso19111.select.FacadeRequest α)) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.select.FacadeCandidates α)) := do
  let { filter := filter, policy := policy, authority := authority, epochs := (source_epoch, target_epoch) } := request
  let t'1 ← Gen.iso19111.factory.DatabaseContext.create (α := α)
  let db := t'1
  let rules : Gen.iso19111.json.InitRules := (Gen.network.active_or_environment (α := α)).init_rules.getD (Gen.context.Context.default_init_rules (α := α))
  let t'2 ← (Gen.iso19111.json.create_from_user_input_with_init_rules (α := α)) ((Gen.iso19111.factory.add_type_crs_if_needed (α := α)) source) db rules
  let source_crs := t'2
  let t'3 ← (Gen.iso19111.json.create_from_user_input_with_init_rules (α := α)) ((Gen.iso19111.factory.add_type_crs_if_needed (α := α)) target) db rules
  let target_crs := t'3
  let mut context := (Gen.iso19111.factory.CoordinateOperationContext.create (α := α)) db authority
  match filter.area_of_interest with
  | some bbox =>
    let (t'5, t'6) := Gen.iso19111.factory.CoordinateOperationContext.set_area_of_interest (α := α) context (some ((Gen.iso19111.model.ObjectDomain.from_bounding_box (α := α)) bbox))
    context := t'6
  | _ =>
    pure ()
  let (t'8, t'9) := Gen.iso19111.factory.CoordinateOperationContext.set_spatial_criterion (α := α) context Gen.iso19111.factory.SpatialCriterion.PartialIntersection
  context := t'9
  let grids := Gen.network.active_or_environment (α := α)
  let (t'11, t'12) := Gen.iso19111.factory.CoordinateOperationContext.set_grid_availability_use (α := α) context (let t'10 := policy; match t'10 with | Gen.iso19111.alternatives.BestPolicy.Discard => (if (¬ (grids.enabled = true)) then Gen.iso19111.factory.GridAvailabilityUse.DiscardIfMissing else (match t'10 with | _ => Gen.iso19111.factory.GridAvailabilityUse.KnownAvailable)) | _ => (match t'10 with | _ => Gen.iso19111.factory.GridAvailabilityUse.KnownAvailable))
  context := t'12
  let search := fun (context'13 : (Gen.iso19111.factory.CoordinateOperationContext α)) => Gen.iso19111.factory.CoordinateOperationFactory.create_operations_at_epochs (α := α) (Gen.iso19111.factory.CoordinateOperationFactory.create (α := α)) source_crs source_epoch target_crs target_epoch context'13
  let t'14 ← search context
  let registered := t'14
  let registered_count := Int.ofNat registered.size
  let operations := registered.filter (fun (operation : (Gen.iso19111.model.CoordinateOperation α)) => Gen.iso19111.select.CandidateFilter.keeps (α := α) filter operation)
  if (operations.isEmpty = true) ∧ (registered_count > (0 : Int)) then
    throw (Gen.iso19111.model.FactoryError.Format ("every operation from " ++ source ++ " to " ++ target ++ " is filtered out"))
  let extents := (Gen.iso19111.factory.sort_extents (α := α)) context source_crs target_crs
  let network := grids.enabled
  let discards := (decide (policy = Gen.iso19111.alternatives.BestPolicy.Discard)) && (!network)
  let availability := if discards = true then Gen.iso19111.factory.GridAvailabilityUse.UseForSorting else Gen.iso19111.factory.GridAvailabilityUse.KnownAvailable
  let ranked := (Gen.iso19111.select.rank (α := α)) operations db source_crs target_crs availability extents
  let ranked'15 := if discards = true then ((Gen.iso19111.select.discard_missing (α := α)) ranked) else ranked
  let engineering_end := ((Gen.iso19111.select.is_engineering (α := α)) source_crs) || ((Gen.iso19111.select.is_engineering (α := α)) target_crs)
  let ranked'16 := if engineering_end = true then ((Gen.iso19111.select.first_instantiable (α := α)) ranked'15 policy db) else ranked'15
  if ranked'16.isEmpty = true then
    throw (Gen.iso19111.model.FactoryError.Format ("no operation from " ++ source ++ " to " ++ target))
  let geocentric := match source_crs with | Gen.iso19111.model.Crs.Geodetic (Gen.iso19111.model.GeodeticCRS.Geocentric _) => true | _ => false
  let source_part := (Gen.iso19111.select.horizontal_crs (α := α)) source_crs
  let target_part := (Gen.iso19111.select.horizontal_crs (α := α)) target_crs
  let t'17 := ranked'16
  let part__18 := t'17
  if ((part__18.size = 1)) then
    let operation := (Rs.idx part__18 0).1
    let characteristics := (Rs.idx part__18 0).2
    let grids'19 := ((Gen.iso19111.select.proj_grids (α := α)) operation db).toOption.getD ((Gen.iso19111.select.grid_names (α := α)) operation)
    if (characteristics.exportable = true) ∧ ((((policy ≠ Gen.iso19111.alternatives.BestPolicy.Warn) ∨ (network = true)) ∨ (engineering_end = true)) ∨ ((grids'19.all (fun (grid : String) => (Gen.gridpath.known_available (α := α)) grid)) = true)) then
      let preparer := ({ db := db, source := source_crs, target := target_crs, source_to_crs := none, target_to_crs := none, geocentric := geocentric, source_order := ({ lon_lat := false, lat_lon := false } : Gen.iso19111.alternatives.DegreeOrder), target_order := ({ lon_lat := false, lat_lon := false } : Gen.iso19111.alternatives.DegreeOrder), optional_grids_serve := true } : (Gen.iso19111.select.Preparer α))
      let mut items := Gen.iso19111.select.Preparer.prepare (α := α) preparer ranked'16
      items := Rs.slice items 0 (1 : Int)
      return ({ items := items, first := operation, source_axes := Gen.iso19111.alternatives.SourceAxes.Plain, target_axes := Gen.iso19111.alternatives.SourceAxes.Plain, first_axis := Gen.iso19111.alternatives.FirstAxis.Other, source := source_crs, target := target_crs } : (Gen.iso19111.select.FacadeCandidates α))
  else
    match t'17 with
    | _ =>
      pure ()
  let t'21 ← (Gen.iso19111.select.base_to_crs (α := α)) source_part db
  let source_to_crs := t'21
  let t'22 ← (Gen.iso19111.select.base_to_crs (α := α)) target_part db
  let target_to_crs := t'22
  let (source_lon_lat, source_lat_lon) := (Gen.iso19111.select.degree_order (α := α)) source_part
  let (target_lon_lat, target_lat_lon) := (Gen.iso19111.select.degree_order (α := α)) target_part
  let preparer := ({ db := db, source := source_crs, target := target_crs, source_to_crs := source_to_crs, target_to_crs := target_to_crs, geocentric := geocentric, source_order := ({ lon_lat := source_lon_lat, lat_lon := source_lat_lon } : Gen.iso19111.alternatives.DegreeOrder), target_order := ({ lon_lat := target_lon_lat, lat_lon := target_lat_lon } : Gen.iso19111.alternatives.DegreeOrder), optional_grids_serve := true } : (Gen.iso19111.select.Preparer α))
  let mut prepared := Gen.iso19111.select.Preparer.prepare (α := α) preparer ranked'16
  if ((policy ≠ Gen.iso19111.alternatives.BestPolicy.Discard) ∧ (¬ (network = true))) ∧ (¬ ((prepared.any (fun (item : (Gen.iso19111.alternatives.Item α)) => (!item.approximate) && item.instantiable)) = true)) then
    let mut discard_context := context
    let (t'23, t'24) := Gen.iso19111.factory.CoordinateOperationContext.set_grid_availability_use (α := α) discard_context Gen.iso19111.factory.GridAvailabilityUse.DiscardIfMissing
    discard_context := t'24
    let discard_ops : (Array (Gen.iso19111.model.CoordinateOperation α)) := ((search discard_context).toOption.getD default).filter (fun (operation : (Gen.iso19111.model.CoordinateOperation α)) => Gen.iso19111.select.CandidateFilter.keeps (α := α) filter operation)
    let discarded := (Gen.iso19111.select.rank (α := α)) discard_ops db source_crs target_crs Gen.iso19111.factory.GridAvailabilityUse.UseForSorting extents
    let rerun := Gen.iso19111.select.Preparer.prepare (α := α) preparer discarded
    if ¬ (rerun.isEmpty = true) then
      prepared := prepared.filter (fun (item : (Gen.iso19111.alternatives.Item α)) => !item.approximate)
      prepared := prepared ++ rerun
  let some first := Option.map (fun (item : (Gen.iso19111.alternatives.Item α)) => item.iso) (Rs.getO prepared 0)
    | throw (Gen.iso19111.model.FactoryError.Format ("no operation from " ++ source ++ " to " ++ target))
  let mut t'25 : (Gen.iso19111.alternatives.SourceAxes α) := default
  if geocentric = true then
    let t'26 ← (Gen.iso19111.select.geocentric_to_lon_lat (α := α)) source_crs db
    t'25 := Gen.iso19111.alternatives.SourceAxes.Geocentric t'26
  else
    t'25 := Gen.iso19111.alternatives.SourceAxes.Plain
  let source_axes := t'25
  let target_axes := if (match target_crs with | Gen.iso19111.model.Crs.Geodetic (Gen.iso19111.model.GeodeticCRS.Geocentric _) => true | _ => false) = true then ((Option.map Gen.iso19111.alternatives.SourceAxes.Geocentric ((Gen.iso19111.select.geocentric_to_lon_lat (α := α)) target_crs db).toOption).getD Gen.iso19111.alternatives.SourceAxes.Plain) else Gen.iso19111.alternatives.SourceAxes.Plain
  return ({ items := prepared, first := first, source_axes := source_axes, target_axes := target_axes, first_axis := if ((Gen.iso19111.select.lat_or_northing_first (α := α)) target_crs) = true then Gen.iso19111.alternatives.FirstAxis.LatitudeOrNorthing else Gen.iso19111.alternatives.FirstAxis.Other, source := source_crs, target := target_crs } : (Gen.iso19111.select.FacadeCandidates α))

@[nospecialize] def Gen.iso19111.select.select_alternatives_in_area_with_rules {α : Type} [Num α] (source : String) (target : String) (policy : Gen.iso19111.alternatives.BestPolicy) (filter : (Gen.iso19111.select.CandidateFilter α)) (authority : String) (area : (Option (Gen.iso19111.model.ObjectDomain α))) (rules : Gen.iso19111.json.InitRules) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.select.Selection α)) := do
  let t'1 ← Gen.iso19111.factory.DatabaseContext.create (α := α)
  let db := t'1
  let t'2 ← (Gen.iso19111.json.create_from_user_input_with_init_rules (α := α)) ((Gen.iso19111.factory.add_type_crs_if_needed (α := α)) source) db rules
  let source_crs := t'2
  let t'3 ← (Gen.iso19111.json.create_from_user_input_with_init_rules (α := α)) ((Gen.iso19111.factory.add_type_crs_if_needed (α := α)) target) db rules
  let target_crs := t'3
  (Gen.iso19111.select.select_alternatives_for_crs (α := α)) db source_crs target_crs (source, target) ({ policy := policy, filter := filter, authority := authority, area := area, epochs := (none, none) } : (Gen.iso19111.select.SelectionRequest α))

@[nospecialize] def Gen.iso19111.select.select_alternatives_in_area {α : Type} [Num α] (source : String) (target : String) (policy : Gen.iso19111.alternatives.BestPolicy) (filter : (Gen.iso19111.select.CandidateFilter α)) (authority : String) (area : (Option (Gen.iso19111.model.ObjectDomain α))) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.select.Selection α)) :=
  (Gen.iso19111.select.select_alternatives_in_area_with_rules (α := α)) source target policy filter authority area Gen.iso19111.json.InitRules.Iso19111

@[nospecialize] def Gen.iso19111.select.select_alternatives_with_authority {α : Type} [Num α] (source : String) (target : String) (policy : Gen.iso19111.alternatives.BestPolicy) (filter : (Gen.iso19111.select.CandidateFilter α)) (authority : String) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.select.Selection α)) :=
  (Gen.iso19111.select.select_alternatives_in_area (α := α)) source target policy filter authority none

@[nospecialize] def Gen.iso19111.select.select_alternatives {α : Type} [Num α] (source : String) (target : String) (policy : Gen.iso19111.alternatives.BestPolicy) (filter : (Gen.iso19111.select.CandidateFilter α)) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.select.Selection α)) :=
  (Gen.iso19111.select.select_alternatives_with_authority (α := α)) source target policy filter ""

end ProjModel
