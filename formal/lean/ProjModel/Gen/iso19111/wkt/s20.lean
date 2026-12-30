-- Written by formal/extract from src/iso19111/wkt.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.crs.s15
import ProjModel.Gen.iso19111.bound.s02
import ProjModel.Gen.iso19111.bound.s04
import ProjModel.Gen.iso19111.esri_parammap.s02
import ProjModel.Gen.iso19111.factory.s03
import ProjModel.Gen.iso19111.factory.s19
import ProjModel.Gen.iso19111.model.s00
import ProjModel.Gen.iso19111.model.s01
import ProjModel.Gen.iso19111.model.s02
import ProjModel.Gen.iso19111.model.s03
import ProjModel.Gen.iso19111.model.s04
import ProjModel.Gen.iso19111.model.s05
import ProjModel.Gen.iso19111.model.s16
import ProjModel.Gen.iso19111.wkt.niche.s05
import ProjModel.Gen.iso19111.wkt.niche.s17
import ProjModel.Gen.iso19111.wkt.s00
import ProjModel.Gen.iso19111.wkt.s01
import ProjModel.Gen.iso19111.wkt.s02
import ProjModel.Gen.iso19111.wkt.s03
import ProjModel.Gen.iso19111.wkt.s04
import ProjModel.Gen.iso19111.wkt.s05
import ProjModel.Gen.iso19111.wkt.s16
import ProjModel.Gen.iso19111.wkt.s19
import ProjModel.Gen.iso19111.wkt_import.s01

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.iso19111.wkt.nonconformant_projected_2d {α : Type} [Num α] (crs : (Gen.iso19111.model.ProjectedCRS α)) (db : (Option (Gen.iso19111.factory.DatabaseContext α))) : (Gen.iso19111.model.ProjectedCRS α) := Id.run do
  let mut demoted := Gen.iso19111.model.ProjectedCRS.demote_to_2d (α := α) crs db
  demoted := ({ demoted with identified := ({ demoted.identified with allow_non_conformant_wkt1 := false } : (Gen.iso19111.model.Identified α)) } : (Gen.iso19111.model.ProjectedCRS α))
  match db with
  | some db'1 =>
    let epsg := (Gen.iso19111.factory.AuthorityFactory.create (α := α)) db'1 "EPSG"
    let t'3 := Gen.iso19111.model.ProjectedCRS.identify_with (α := α) demoted (some epsg)
    let part__4 := t'3
    if ((part__4.size = 1) ∧ (((match (Rs.idx part__4 0).1 with | Gen.iso19111.model.Crs.Projected found => true | _ => false) = true) ∧ ((Rs.idx part__4 0).2 = (100 : Int)))) then
      let (found) := (match (Rs.idx part__4 0).1 with | Gen.iso19111.model.Crs.Projected found => (found) | _ => default : (Gen.iso19111.model.ProjectedCRS α))
      let mut found'5 := found
      found'5 := ({ found'5 with identified := ({ found'5.identified with allow_non_conformant_wkt1 := false } : (Gen.iso19111.model.Identified α)) } : (Gen.iso19111.model.ProjectedCRS α))
      return found'5
    else
      match t'3 with
      | _ =>
        pure ()
  | _ =>
    pure ()
  return demoted

set_option genInjectivity false in
set_option genSizeOf false in
structure Gen.iso19111.wkt.export_bound.Cycle (α : Type) [Num α] where
  iso19111_wkt_export_bound : ∀ (crs : (Gen.iso19111.model.BoundCRS α)) (formatter : (Gen.iso19111.wkt.WktFormatter α)), (Except Gen.iso19111.model.FactoryError (Gen.iso19111.wkt.WktFormatter α))
  iso19111_wkt_export_compound : ∀ (crs : (Gen.iso19111.model.CompoundCRS α)) (formatter : (Gen.iso19111.wkt.WktFormatter α)), (Except Gen.iso19111.model.FactoryError (Gen.iso19111.wkt.WktFormatter α))
  iso19111_wkt_export_concatenated : ∀ (concatenated : (Gen.iso19111.model.ConcatenatedOperation α)) (formatter : (Gen.iso19111.wkt.WktFormatter α)), (Except Gen.iso19111.model.FactoryError (Gen.iso19111.wkt.WktFormatter α))
  iso19111_wkt_export_concatenated_body : ∀ (concatenated : (Gen.iso19111.model.ConcatenatedOperation α)) (source : (Gen.iso19111.model.Crs α)) (target : (Gen.iso19111.model.Crs α)) (formatter : (Gen.iso19111.wkt.WktFormatter α)), (Except Gen.iso19111.model.FactoryError (Gen.iso19111.wkt.WktFormatter α))
  iso19111_wkt_export_crs : ∀ (crs : (Gen.iso19111.model.Crs α)) (formatter : (Gen.iso19111.wkt.WktFormatter α)), (Except Gen.iso19111.model.FactoryError (Gen.iso19111.wkt.WktFormatter α))
  iso19111_wkt_export_ellipsoidal_height_compound : ∀ (crs : (Gen.iso19111.model.GeographicCRS α)) (formatter : (Gen.iso19111.wkt.WktFormatter α)), (Except Gen.iso19111.model.FactoryError (Gen.iso19111.wkt.WktFormatter α))
  iso19111_wkt_export_esri_geographic_3d_as_vertcs : ∀ (crs : (Gen.iso19111.model.GeographicCRS α)) (formatter : (Gen.iso19111.wkt.WktFormatter α)), (Except Gen.iso19111.model.FactoryError (Gen.iso19111.wkt.WktFormatter α))
  iso19111_wkt_export_esri_projected_3d : ∀ (crs : (Gen.iso19111.model.ProjectedCRS α)) (formatter : (Gen.iso19111.wkt.WktFormatter α)), (Except Gen.iso19111.model.FactoryError (Bool × (Gen.iso19111.wkt.WktFormatter α)))
  iso19111_wkt_export_geographic : ∀ (crs : (Gen.iso19111.model.GeographicCRS α)) (formatter : (Gen.iso19111.wkt.WktFormatter α)), (Except Gen.iso19111.model.FactoryError (Gen.iso19111.wkt.WktFormatter α))
  iso19111_wkt_export_nonconformant_geographic : ∀ (crs : (Gen.iso19111.model.GeographicCRS α)) (formatter : (Gen.iso19111.wkt.WktFormatter α)), (Except Gen.iso19111.model.FactoryError (Gen.iso19111.wkt.WktFormatter α))
  iso19111_wkt_export_nonconformant_projected : ∀ (crs : (Gen.iso19111.model.ProjectedCRS α)) (formatter : (Gen.iso19111.wkt.WktFormatter α)), (Except Gen.iso19111.model.FactoryError (Gen.iso19111.wkt.WktFormatter α))
  iso19111_wkt_export_operation : ∀ (operation : (Gen.iso19111.model.CoordinateOperation α)) (formatter : (Gen.iso19111.wkt.WktFormatter α)), (Except Gen.iso19111.model.FactoryError (Gen.iso19111.wkt.WktFormatter α))
  iso19111_wkt_export_popular_visualisation_projected : ∀ (crs : (Gen.iso19111.model.ProjectedCRS α)) (formatter : (Gen.iso19111.wkt.WktFormatter α)), (Except Gen.iso19111.model.FactoryError (Gen.iso19111.wkt.WktFormatter α))
  iso19111_wkt_export_projected : ∀ (crs : (Gen.iso19111.model.ProjectedCRS α)) (formatter : (Gen.iso19111.wkt.WktFormatter α)), (Except Gen.iso19111.model.FactoryError (Gen.iso19111.wkt.WktFormatter α))
  iso19111_wkt_export_projected_ellipsoidal_height : ∀ (crs : (Gen.iso19111.model.ProjectedCRS α)) (formatter : (Gen.iso19111.wkt.WktFormatter α)), (Except Gen.iso19111.model.FactoryError (Gen.iso19111.wkt.WktFormatter α))
  iso19111_wkt_export_source_and_target : ∀ (source : (Option (Gen.iso19111.model.Crs α))) (target : (Option (Gen.iso19111.model.Crs α))) (usage_disabled : Int) (formatter : (Gen.iso19111.wkt.WktFormatter α)), (Except Gen.iso19111.model.FactoryError (Gen.iso19111.wkt.WktFormatter α))
  iso19111_wkt_export_transformation : ∀ (transformation : (Gen.iso19111.model.Transformation α)) (formatter : (Gen.iso19111.wkt.WktFormatter α)), (Except Gen.iso19111.model.FactoryError (Gen.iso19111.wkt.WktFormatter α))

@[nospecialize] def Gen.iso19111.wkt.export_bound.once {α : Type} [Num α] (rec' : Unit → Gen.iso19111.wkt.export_bound.Cycle α) (crs : (Gen.iso19111.model.BoundCRS α)) (formatter : (Gen.iso19111.wkt.WktFormatter α)) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.wkt.WktFormatter α)) := do
  let mut formatter := formatter
  if formatter.wkt2 = true then
    let t'2 := Gen.iso19111.wkt.WktFormatter.start_node (α := α) formatter "BOUNDCRS" Gen.iso19111.wkt.NodeId.Absent
    formatter := t'2
    let t'4 := Gen.iso19111.wkt.WktFormatter.start_node (α := α) formatter "SOURCECRS" Gen.iso19111.wkt.NodeId.Absent
    formatter := t'4
    let t'6 ← (rec' ()).iso19111_wkt_export_crs crs.source formatter
    formatter := t'6
    let t'8 := Gen.iso19111.wkt.WktFormatter.end_node (α := α) formatter
    formatter := t'8
    let t'10 := Gen.iso19111.wkt.WktFormatter.start_node (α := α) formatter "TARGETCRS" Gen.iso19111.wkt.NodeId.Absent
    formatter := t'10
    let t'12 ← (rec' ()).iso19111_wkt_export_crs crs.target formatter
    formatter := t'12
    let t'14 := Gen.iso19111.wkt.WktFormatter.end_node (α := α) formatter
    formatter := t'14
    formatter := ({ formatter with abridged := true } : (Gen.iso19111.wkt.WktFormatter α))
    let t'16 ← (rec' ()).iso19111_wkt_export_operation crs.transformation formatter
    formatter := t'16
    formatter := ({ formatter with abridged := false } : (Gen.iso19111.wkt.WktFormatter α))
    let t'18 := Gen.iso19111.wkt.WktFormatter.base_usage (α := α) formatter crs.identified
    formatter := t'18
    let t'20 := Gen.iso19111.wkt.WktFormatter.end_node (α := α) formatter
    formatter := t'20
    return formatter
  match crs.transformation with
  | Gen.iso19111.model.CoordinateOperation.Transformation transformation =>
    match Gen.iso19111.model.Transformation.height_to_geographic_3d_filename (α := α) transformation with
    | some grid =>
      let hub_name := Gen.iso19111.model.Crs.name (α := α) (Gen.iso19111.model.BoundCRS.target_crs (α := α) crs)
      let for_compound := decide (formatter.compound_geog_name = (some hub_name))
      if (((Gen.iso19111.bound.hub_is_wgs84 (α := α)) (Gen.iso19111.model.BoundCRS.target_crs (α := α) crs)) = true) ∨ (for_compound = true) then
        formatter := ({ formatter with vdatum_grid := some grid } : (Gen.iso19111.wkt.WktFormatter α))
        let t'25 := (rec' ()).iso19111_wkt_export_crs (Gen.iso19111.model.BoundCRS.source_crs (α := α) crs) formatter
        match t'25 with
        | .ok t'24 =>
          formatter := t'24
        | .error _ => pure ()
        let exported := Except.map (fun _ => ()) t'25
        formatter := ({ formatter with vdatum_grid := none } : (Gen.iso19111.wkt.WktFormatter α))
        exported
        return formatter
    | _ =>
      pure ()
    if (((Gen.iso19111.bound.hub_is_wgs84 (α := α)) (Gen.iso19111.model.BoundCRS.target_crs (α := α) crs)) = true) ∧ ((Gen.iso19111.model.OperationMethod.epsg_text (α := α) (Gen.iso19111.model.Transformation.method' (α := α) transformation)) = "9615") then
      match Gen.iso19111.model.Transformation.nadgrids_filename (α := α) transformation with
      | some grid =>
        formatter := ({ formatter with hdatum_grid := some grid } : (Gen.iso19111.wkt.WktFormatter α))
        let t'30 := (rec' ()).iso19111_wkt_export_crs crs.source formatter
        match t'30 with
        | .ok t'29 =>
          formatter := t'29
        | .error _ => pure ()
        let exported := Except.map (fun _ => ()) t'30
        formatter := ({ formatter with hdatum_grid := none } : (Gen.iso19111.wkt.WktFormatter α))
        exported
        return formatter
      | _ =>
        pure ()
    if ((Gen.iso19111.bound.hub_is_wgs84 (α := α)) (Gen.iso19111.model.BoundCRS.target_crs (α := α) crs)) = true then
      match Gen.iso19111.model.Transformation.towgs84_strict (α := α) transformation with
      | .ok (some params) =>
        formatter := ({ formatter with towgs84 := some params } : (Gen.iso19111.wkt.WktFormatter α))
        let t'35 := (rec' ()).iso19111_wkt_export_crs crs.source formatter
        match t'35 with
        | .ok t'34 =>
          formatter := t'34
        | .error _ => pure ()
        let exported := Except.map (fun _ => ()) t'35
        formatter := ({ formatter with towgs84 := none } : (Gen.iso19111.wkt.WktFormatter α))
        exported
        return formatter
      | _ =>
        pure ()
  | _ =>
    pure ()
  throw (Gen.iso19111.model.FactoryError.Format "WKT1 bound CRS export requires a WGS 84 hub and TOWGS84 parameters")

@[nospecialize] def Gen.iso19111.wkt.export_compound.once {α : Type} [Num α] (rec' : Unit → Gen.iso19111.wkt.export_bound.Cycle α) (crs : (Gen.iso19111.model.CompoundCRS α)) (formatter : (Gen.iso19111.wkt.WktFormatter α)) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.wkt.WktFormatter α)) := do
  let mut formatter := formatter
  if ((¬ (formatter.wkt2 = true)) ∧ (formatter.esri = true)) ∧ ((Int.ofNat crs.components.size) = (2 : Int)) then
    let t'2 ← (rec' ()).iso19111_wkt_export_crs (Rs.idx crs.components (0 : Int)) formatter
    formatter := t'2
    let t'4 ← (rec' ()).iso19111_wkt_export_crs (Rs.idx crs.components (1 : Int)) formatter
    formatter := t'4
    return formatter
  let keyword := if formatter.wkt2 = true then "COMPOUNDCRS" else "COMPD_CS"
  let t'6 := Gen.iso19111.wkt.WktFormatter.start_node (α := α) formatter keyword ((Gen.iso19111.wkt.node_from_ids (α := α)) crs.identified.identifiers)
  formatter := t'6
  let t'8 := Gen.iso19111.wkt.WktFormatter.add_quoted (α := α) formatter (Gen.iso19111.model.CompoundCRS.name (α := α) crs)
  formatter := t'8
  let previous_geog := formatter.compound_geog_name
  match Rs.getO crs.components 0 with
  | some first =>
    formatter := ({ formatter with compound_geog_name := Option.map (fun (geographic : (Gen.iso19111.model.GeographicCRS α)) => Gen.iso19111.model.GeographicCRS.name (α := α) geographic) ((Gen.iso19111.bound.extract_geographic (α := α)) first) } : (Gen.iso19111.wkt.WktFormatter α))
  | _ =>
    pure ()
  for component in crs.components do
    let t'12 ← (rec' ()).iso19111_wkt_export_crs component formatter
    formatter := t'12
  formatter := ({ formatter with compound_geog_name := previous_geog } : (Gen.iso19111.wkt.WktFormatter α))
  let t'14 := Gen.iso19111.wkt.WktFormatter.base_usage (α := α) formatter crs.identified
  formatter := t'14
  let t'16 := Gen.iso19111.wkt.WktFormatter.end_node (α := α) formatter
  formatter := t'16
  return formatter

@[nospecialize] def Gen.iso19111.wkt.export_concatenated.once {α : Type} [Num α] (rec' : Unit → Gen.iso19111.wkt.export_bound.Cycle α) (concatenated : (Gen.iso19111.model.ConcatenatedOperation α)) (formatter : (Gen.iso19111.wkt.WktFormatter α)) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.wkt.WktFormatter α)) := do
  let mut formatter := formatter
  let t'1 ← Gen.iso19111.model.ConcatenatedOperation.proj_based_transformation (α := α) concatenated
  match t'1 with
  | some transformation =>
    let t'4 := (rec' ()).iso19111_wkt_export_transformation transformation formatter
    match t'4 with
    | .ok t'3 =>
      formatter := t'3
    | .error _ => pure ()
    Except.map (fun _ => ()) t'4
    return formatter
  | _ =>
    pure ()
  if (¬ (formatter.wkt2 = true)) ∨ (¬ (formatter.keywords_2019 = true)) then
    throw (Gen.iso19111.model.FactoryError.Format "Transformation can only be exported to WKT2:2019")
  let t'5 ← Rs.okOr (Gen.iso19111.model.ConcatenatedOperation.crs_pair (α := α) concatenated) (Gen.iso19111.model.FactoryError.Format ("concatenated operation " ++ (Gen.iso19111.model.ConcatenatedOperation.name (α := α) concatenated) ++ " has no CRS pair"))
  let (source, target) := t'5
  let t'7 := Gen.iso19111.wkt.WktFormatter.start_node (α := α) formatter "CONCATENATEDOPERATION" ((Gen.iso19111.wkt.node_from_ids (α := α)) concatenated.identified.identifiers)
  formatter := t'7
  let t'9 := Gen.iso19111.wkt.WktFormatter.add_quoted (α := α) formatter (Gen.iso19111.model.ConcatenatedOperation.name (α := α) concatenated)
  formatter := t'9
  match concatenated.version with
  | some version =>
    let t'12 := Gen.iso19111.wkt.WktFormatter.start_node (α := α) formatter "VERSION" Gen.iso19111.wkt.NodeId.Absent
    formatter := t'12
    let t'14 := Gen.iso19111.wkt.WktFormatter.add_quoted (α := α) formatter version
    formatter := t'14
    let t'16 := Gen.iso19111.wkt.WktFormatter.end_node (α := α) formatter
    formatter := t'16
  | _ =>
    pure ()
  let disabled := if (!concatenated.identified.domains.isEmpty) then (1 : Int) else 0
  formatter := ({ formatter with usage_disabled := formatter.usage_disabled + disabled } : (Gen.iso19111.wkt.WktFormatter α))
  let t'20 := (rec' ()).iso19111_wkt_export_concatenated_body concatenated source target formatter
  match t'20 with
  | .ok t'19 =>
    formatter := t'19
  | .error _ => pure ()
  let exported := Except.map (fun _ => ()) t'20
  formatter := ({ formatter with usage_disabled := formatter.usage_disabled - disabled } : (Gen.iso19111.wkt.WktFormatter α))
  let t'21 ← exported
  match Gen.iso19111.model.ConcatenatedOperation.accuracy_text' (α := α) concatenated with
  | some text =>
    let t'24 := Gen.iso19111.wkt.WktFormatter.start_node (α := α) formatter "OPERATIONACCURACY" Gen.iso19111.wkt.NodeId.Absent
    formatter := t'24
    let t'26 := Gen.iso19111.wkt.WktFormatter.add_raw (α := α) formatter text
    formatter := t'26
    let t'28 := Gen.iso19111.wkt.WktFormatter.end_node (α := α) formatter
    formatter := t'28
  | _ =>
    pure ()
  let t'31 := Gen.iso19111.wkt.WktFormatter.base_usage (α := α) formatter concatenated.identified
  formatter := t'31
  let t'33 := Gen.iso19111.wkt.WktFormatter.end_node (α := α) formatter
  formatter := t'33
  return formatter

@[nospecialize] def Gen.iso19111.wkt.export_concatenated_body.once {α : Type} [Num α] (rec' : Unit → Gen.iso19111.wkt.export_bound.Cycle α) (concatenated : (Gen.iso19111.model.ConcatenatedOperation α)) (source : (Gen.iso19111.model.Crs α)) (target : (Gen.iso19111.model.Crs α)) (formatter : (Gen.iso19111.wkt.WktFormatter α)) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.wkt.WktFormatter α)) := do
  let mut formatter := formatter
  let can_export_id := !(formatter.id_on_top_only && ((Gen.iso19111.wkt.top_has_id (α := α)) formatter))
  for (keyword, crs) in #[("SOURCECRS", source), ("TARGETCRS", target)] do
    let t'2 := Gen.iso19111.wkt.WktFormatter.start_node (α := α) formatter keyword Gen.iso19111.wkt.NodeId.Absent
    formatter := t'2
    if (can_export_id = true) ∧ (¬ ((Gen.iso19111.model.Crs.identifiers (α := α) crs).isEmpty = true)) then
      let t'4 := Gen.iso19111.wkt.WktFormatter.simul_cur_node_has_id_cleared (α := α) formatter
      formatter := t'4
    let t'6 ← (rec' ()).iso19111_wkt_export_crs crs formatter
    formatter := t'6
    let t'8 := Gen.iso19111.wkt.WktFormatter.end_node (α := α) formatter
    formatter := t'8
  for step in Gen.iso19111.model.ConcatenatedOperation.steps' (α := α) concatenated do
    let t'10 := Gen.iso19111.wkt.WktFormatter.start_node (α := α) formatter "STEP" Gen.iso19111.wkt.NodeId.Absent
    formatter := t'10
    let operation := Gen.iso19111.model.ConcatenatedStep.oriented_operation (α := α) step
    if (can_export_id = true) ∧ (¬ ((Gen.iso19111.model.CoordinateOperation.identifiers (α := α) operation).isEmpty = true)) then
      let t'12 := Gen.iso19111.wkt.WktFormatter.simul_cur_node_has_id_cleared (α := α) formatter
      formatter := t'12
    let t'14 ← (rec' ()).iso19111_wkt_export_operation operation formatter
    formatter := t'14
    let t'16 := Gen.iso19111.wkt.WktFormatter.end_node (α := α) formatter
    formatter := t'16
  return formatter

@[nospecialize] def Gen.iso19111.wkt.export_crs.once {α : Type} [Num α] (rec' : Unit → Gen.iso19111.wkt.export_bound.Cycle α) (crs : (Gen.iso19111.model.Crs α)) (formatter : (Gen.iso19111.wkt.WktFormatter α)) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.wkt.WktFormatter α)) := do
  let mut formatter := formatter
  match crs with
  | Gen.iso19111.model.Crs.Geographic crs'1 =>
    let t'4 ← (rec' ()).iso19111_wkt_export_geographic crs'1 formatter
    formatter := t'4
  | Gen.iso19111.model.Crs.Geodetic (Gen.iso19111.model.GeodeticCRS.Geographic crs'5) =>
    let t'8 ← (rec' ()).iso19111_wkt_export_geographic crs'5 formatter
    formatter := t'8
  | Gen.iso19111.model.Crs.Geodetic (Gen.iso19111.model.GeodeticCRS.Geocentric crs'9) =>
    let t'12 ← Gen.iso19111.wkt.export_geocentric (α := α) crs'9 formatter
    formatter := t'12
  | Gen.iso19111.model.Crs.Geodetic (Gen.iso19111.model.GeodeticCRS.Spherical crs'13) =>
    let t'16 ← Gen.iso19111.wkt.export_spherical (α := α) crs'13.identified crs'13.datum crs'13.ensemble crs'13.coordinate_system formatter
    formatter := t'16
  | Gen.iso19111.model.Crs.Projected crs'17 =>
    let t'20 ← (rec' ()).iso19111_wkt_export_projected crs'17 formatter
    formatter := t'20
  | Gen.iso19111.model.Crs.Vertical crs'21 =>
    let t'24 ← Gen.iso19111.wkt.export_vertical (α := α) crs'21 formatter
    formatter := t'24
  | Gen.iso19111.model.Crs.Compound crs'25 =>
    let t'28 ← (rec' ()).iso19111_wkt_export_compound crs'25 formatter
    formatter := t'28
  | Gen.iso19111.model.Crs.Bound crs'29 =>
    let t'32 ← (rec' ()).iso19111_wkt_export_bound crs'29 formatter
    formatter := t'32
  | Gen.iso19111.model.Crs.Engineering crs'33 =>
    let t'36 ← Gen.iso19111.wkt.export_engineering (α := α) crs'33 formatter
    formatter := t'36
  | Gen.iso19111.model.Crs.DerivedProjected crs'37 =>
    let t'40 ← Gen.iso19111.wkt.niche.export_derived_projected (α := α) crs'37 formatter
    formatter := t'40
  | Gen.iso19111.model.Crs.Temporal crs'41 =>
    let t'44 ← Gen.iso19111.wkt.niche.export_temporal (α := α) crs'41 formatter
    formatter := t'44
  | Gen.iso19111.model.Crs.Parametric crs'45 =>
    let t'48 ← Gen.iso19111.wkt.niche.export_parametric (α := α) crs'45 formatter
    formatter := t'48
  | Gen.iso19111.model.Crs.Derived crs'49 =>
    let t'52 ← Gen.iso19111.wkt.niche.export_derived (α := α) crs'49 formatter
    formatter := t'52
  return formatter

@[nospecialize] def Gen.iso19111.wkt.export_ellipsoidal_height_compound.once {α : Type} [Num α] (rec' : Unit → Gen.iso19111.wkt.export_bound.Cycle α) (crs : (Gen.iso19111.model.GeographicCRS α)) (formatter : (Gen.iso19111.wkt.WktFormatter α)) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.wkt.WktFormatter α)) := do
  let mut formatter := formatter
  let flat := (Gen.iso19111.wkt.horizontal_for_compound (α := α)) crs formatter
  let some height := Rs.getO crs.coordinate_system.axes (2 : Int)
    | throw (Gen.iso19111.model.FactoryError.Format "a geographic 3D CRS has no ellipsoidal height axis")
  let vertical_name := "Ellipsoid (" ++ (Gen.iso19111.model.UnitOfMeasure.name' (α := α) (Gen.iso19111.model.Axis.unit' (α := α) height)) ++ ")"
  let compound_name := (Gen.iso19111.model.GeographicCRS.name (α := α) crs) ++ " + " ++ vertical_name
  let vertical : (Gen.iso19111.model.VerticalCRS α) := ({ identified := (Gen.iso19111.model.Identified.named (α := α)) vertical_name, datum := some ({ realization_method := none, identified := (Gen.iso19111.model.Identified.named (α := α)) "Ellipsoid", wkt1_type := "2002", frame_epoch := none, deformation_model := none } : (Gen.iso19111.model.VerticalReferenceFrame α)), ensemble := none, coordinate_system := ({ identified := Gen.iso19111.model.Identified.default' (α := α), axis := height } : (Gen.iso19111.model.VerticalCS α)), geoid_models := #[] } : (Gen.iso19111.model.VerticalCRS α))
  let t'2 := Gen.iso19111.wkt.WktFormatter.start_node (α := α) formatter "COMPD_CS" Gen.iso19111.wkt.NodeId.Absent
  formatter := t'2
  let t'4 := Gen.iso19111.wkt.WktFormatter.add_quoted (α := α) formatter compound_name
  formatter := t'4
  let t'6 ← (rec' ()).iso19111_wkt_export_geographic flat formatter
  formatter := t'6
  let t'8 ← Gen.iso19111.wkt.export_vertical (α := α) vertical formatter
  formatter := t'8
  let t'10 := Gen.iso19111.wkt.WktFormatter.end_node (α := α) formatter
  formatter := t'10
  return formatter

@[nospecialize] def Gen.iso19111.wkt.export_esri_geographic_3d_as_vertcs.once {α : Type} [Num α] (rec' : Unit → Gen.iso19111.wkt.export_bound.Cycle α) (crs : (Gen.iso19111.model.GeographicCRS α)) (formatter : (Gen.iso19111.wkt.WktFormatter α)) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.wkt.WktFormatter α)) := do
  let mut formatter := formatter
  let mut flat := crs
  flat := ({ flat with coordinate_system := ({ flat.coordinate_system with axes := Rs.slice flat.coordinate_system.axes 0 (2 : Int) } : (Gen.iso19111.model.EllipsoidalCS α)) } : (Gen.iso19111.model.GeographicCRS α))
  let t'2 ← (rec' ()).iso19111_wkt_export_geographic flat formatter
  formatter := t'2
  match (Gen.iso19111.wkt.esri_ellipsoidal_vertical (α := α)) crs.datum formatter with
  | some vertical =>
    let t'5 := Gen.iso19111.wkt.export_vertical (α := α) vertical formatter
    match t'5 with
    | .ok t'4 =>
      formatter := t'4
    | .error _ => pure ()
    Except.map (fun _ => ()) t'5
    return formatter
  | _ =>
    pure ()
  let some height := Rs.getO crs.coordinate_system.axes (2 : Int)
    | throw (Gen.iso19111.model.FactoryError.Format "a geographic 3D CRS has no ellipsoidal height axis")
  let mut vert_name := match crs.datum with | some datum => (Gen.iso19111.wkt.wkt1_datum_name (α := α)) datum.identified formatter | _ => (match crs.ensemble with | some ensemble => (Gen.iso19111.wkt.wkt1_datum_name (α := α)) ensemble.identified formatter | _ => Gen.iso19111.model.GeographicCRS.name (α := α) crs)
  match Rs.stripPrefix vert_name (Rs.pStr "GCS_") with
  | some rest =>
    vert_name := rest
  | _ =>
    pure ()
  let t'7 := Gen.iso19111.wkt.WktFormatter.start_node (α := α) formatter "VERTCS" Gen.iso19111.wkt.NodeId.Absent
  formatter := t'7
  let t'9 := Gen.iso19111.wkt.WktFormatter.add_quoted (α := α) formatter vert_name
  formatter := t'9
  match crs.datum with
  | some datum =>
    let t'12 := Gen.iso19111.wkt.export_geodetic_datum (α := α) datum formatter
    formatter := t'12
  | _ =>
    match crs.ensemble with
    | some ensemble =>
      let t'16 := Gen.iso19111.wkt.export_ensemble_as_datum (α := α) ensemble formatter
      formatter := t'16
    | _ =>
      pure ()
  let t'19 := Gen.iso19111.wkt.WktFormatter.start_node (α := α) formatter "PARAMETER" Gen.iso19111.wkt.NodeId.Absent
  formatter := t'19
  let t'21 := Gen.iso19111.wkt.WktFormatter.add_quoted (α := α) formatter "Vertical_Shift"
  formatter := t'21
  let t'23 := Gen.iso19111.wkt.WktFormatter.add_number (α := α) formatter (0.0 : α)
  formatter := t'23
  let t'25 := Gen.iso19111.wkt.WktFormatter.end_node (α := α) formatter
  formatter := t'25
  let t'27 := Gen.iso19111.wkt.WktFormatter.start_node (α := α) formatter "PARAMETER" Gen.iso19111.wkt.NodeId.Absent
  formatter := t'27
  let t'29 := Gen.iso19111.wkt.WktFormatter.add_quoted (α := α) formatter "Direction"
  formatter := t'29
  let t'31 := Gen.iso19111.wkt.WktFormatter.add_number (α := α) formatter (if (Gen.iso19111.model.Axis.direction' (α := α) height) = "down" then (-1.0 : α) else (1.0 : α))
  formatter := t'31
  let t'33 := Gen.iso19111.wkt.WktFormatter.end_node (α := α) formatter
  formatter := t'33
  let t'35 := Gen.iso19111.wkt.WktFormatter.export_unit (α := α) formatter (Gen.iso19111.model.Axis.unit' (α := α) height) none
  formatter := t'35
  let t'37 := Gen.iso19111.wkt.WktFormatter.end_node (α := α) formatter
  formatter := t'37
  return formatter

@[nospecialize] def Gen.iso19111.wkt.export_esri_projected_3d.once {α : Type} [Num α] (rec' : Unit → Gen.iso19111.wkt.export_bound.Cycle α) (crs : (Gen.iso19111.model.ProjectedCRS α)) (formatter : (Gen.iso19111.wkt.WktFormatter α)) : (Except Gen.iso19111.model.FactoryError (Bool × (Gen.iso19111.wkt.WktFormatter α))) := do
  let mut formatter := formatter
  let some vertical := (Gen.iso19111.wkt.esri_ellipsoidal_vertical (α := α)) (Gen.iso19111.model.GeodeticCRS.datum (α := α) crs.base) formatter
    | return (false, formatter)
  let flat := Gen.iso19111.model.ProjectedCRS.demote_to_2d (α := α) crs formatter.db
  let t'2 ← (rec' ()).iso19111_wkt_export_projected flat formatter
  formatter := t'2
  let t'4 ← Gen.iso19111.wkt.export_vertical (α := α) vertical formatter
  formatter := t'4
  return (true, formatter)

@[nospecialize] def Gen.iso19111.wkt.export_geographic.once {α : Type} [Num α] (rec' : Unit → Gen.iso19111.wkt.export_bound.Cycle α) (crs : (Gen.iso19111.model.GeographicCRS α)) (formatter : (Gen.iso19111.wkt.WktFormatter α)) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.wkt.WktFormatter α)) := do
  let mut formatter := formatter
  let axes := crs.coordinate_system.axes
  let three_d := decide ((Int.ofNat axes.size) = (3 : Int))
  if ((((¬ (formatter.wkt2 = true)) ∧ (¬ (formatter.esri = true))) ∧ (formatter.strict = true)) ∧ (three_d = true)) ∧ (formatter.output_axis ≠ Gen.iso19111.wkt.OutputAxisRule.No) then
    if crs.identified.allow_non_conformant_wkt1 = true then
      let t'3 := (rec' ()).iso19111_wkt_export_nonconformant_geographic crs formatter
      match t'3 with
      | .ok t'2 =>
        formatter := t'2
      | .error _ => pure ()
      Except.map (fun _ => ()) t'3
      return formatter
    match crs.identified.original_compound with
    | some compound =>
      let t'7 := (rec' ()).iso19111_wkt_export_compound compound formatter
      match t'7 with
      | .ok t'6 =>
        formatter := t'6
      | .error _ => pure ()
      Except.map (fun _ => ()) t'7
      return formatter
    | _ =>
      pure ()
    if formatter.allow_ellipsoidal_height = true then
      let t'11 := (rec' ()).iso19111_wkt_export_ellipsoidal_height_compound crs formatter
      match t'11 with
      | .ok t'10 =>
        formatter := t'10
      | .error _ => pure ()
      Except.map (fun _ => ()) t'11
      return formatter
    throw (Gen.iso19111.model.FactoryError.Format "WKT1 does not support Geographic 3D CRS.")
  if (((¬ (formatter.wkt2 = true)) ∧ (formatter.esri = true)) ∧ (three_d = true)) ∧ (¬ (formatter.allow_linunit = true)) then
    let t'14 := (rec' ()).iso19111_wkt_export_esri_geographic_3d_as_vertcs crs formatter
    match t'14 with
    | .ok t'13 =>
      formatter := t'13
    | .error _ => pure ()
    Except.map (fun _ => ()) t'14
    return formatter
  let keyword := if formatter.wkt2 = true then (if formatter.keywords_2019 = true then "GEOGCRS" else "GEODCRS") else "GEOGCS"
  let mut name := crs.identified.name
  if formatter.esri = true then
    name := (Gen.iso19111.wkt.esri_geographic_name (α := α)) crs.identified (Int.ofNat axes.size) formatter
  else
    if (¬ (formatter.wkt2 = true)) ∧ (crs.identified.deprecated = true) then
      name := name ++ " (deprecated)"
  let t'16 := Gen.iso19111.wkt.WktFormatter.start_node (α := α) formatter keyword ((Gen.iso19111.wkt.node_from_ids (α := α)) crs.identified.identifiers)
  formatter := t'16
  let t'18 := Gen.iso19111.wkt.WktFormatter.add_quoted (α := α) formatter name
  formatter := t'18
  match Option.map (Gen.iso19111.model.Axis.unit' (α := α)) (Rs.getO axes 0) with
  | some unit =>
    formatter := ({ formatter with axis_angular := formatter.axis_angular.push unit } : (Gen.iso19111.wkt.WktFormatter α))
  | _ =>
    pure ()
  let t'20 := Gen.iso19111.wkt.export_geodetic_anchor (α := α) crs.datum crs.ensemble formatter
  formatter := t'20
  match (Gen.iso19111.wkt.geodetic_meridian (α := α)) crs.datum crs.ensemble with
  | some meridian =>
    let t'22 := Gen.iso19111.wkt.export_prime_meridian (α := α) meridian formatter
    formatter := t'22
  | _ =>
    pure ()
  let t'23 := formatter.axis_angular.back?
  formatter := ({ formatter with axis_angular := formatter.axis_angular.pop } : (Gen.iso19111.wkt.WktFormatter α))
  if ¬ (formatter.wkt2 = true) then
    match Option.map (Gen.iso19111.model.Axis.unit' (α := α)) (Rs.getO axes 0) with
    | some unit =>
      let t'25 := Gen.iso19111.wkt.WktFormatter.export_unit (α := α) formatter unit none
      formatter := t'25
    | _ =>
      pure ()
  if (three_d = true) ∧ (formatter.esri = true) then
    match Rs.getO axes (2 : Int) with
    | some axis =>
      let t'27 := Gen.iso19111.wkt.WktFormatter.export_unit (α := α) formatter (Gen.iso19111.model.Axis.unit' (α := α) axis) (some "LINUNIT")
      formatter := t'27
    | _ =>
      pure ()
  let t'29 := Gen.iso19111.wkt.export_cs (α := α) (Gen.iso19111.model.CoordinateSystem.Ellipsoidal crs.coordinate_system) formatter
  formatter := t'29
  let t'31 := Gen.iso19111.wkt.export_extension_proj4 (α := α) crs.identified formatter
  formatter := t'31
  let t'33 := Gen.iso19111.wkt.WktFormatter.base_usage (α := α) formatter crs.identified
  formatter := t'33
  let t'35 := Gen.iso19111.wkt.WktFormatter.end_node (α := α) formatter
  formatter := t'35
  return formatter

@[nospecialize] def Gen.iso19111.wkt.export_nonconformant_geographic.once {α : Type} [Num α] (rec' : Unit → Gen.iso19111.wkt.export_bound.Cycle α) (crs : (Gen.iso19111.model.GeographicCRS α)) (formatter : (Gen.iso19111.wkt.WktFormatter α)) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.wkt.WktFormatter α)) := do
  let mut formatter := formatter
  let flat := (Gen.iso19111.wkt.nonconformant_geographic_2d (α := α)) crs formatter.db
  let compound_name := (Gen.iso19111.model.GeographicCRS.name (α := α) crs) ++ " + " ++ (Gen.iso19111.model.GeographicCRS.name (α := α) crs)
  let t'2 := Gen.iso19111.wkt.WktFormatter.start_node (α := α) formatter "COMPD_CS" Gen.iso19111.wkt.NodeId.Absent
  formatter := t'2
  let t'4 := Gen.iso19111.wkt.WktFormatter.add_quoted (α := α) formatter compound_name
  formatter := t'4
  let t'6 ← (rec' ()).iso19111_wkt_export_geographic flat formatter
  formatter := t'6
  let t'7 := formatter.towgs84
  formatter := ({ formatter with towgs84 := none } : (Gen.iso19111.wkt.WktFormatter α))
  let saved := t'7
  let t'9 ← (rec' ()).iso19111_wkt_export_geographic flat formatter
  formatter := t'9
  formatter := ({ formatter with towgs84 := saved } : (Gen.iso19111.wkt.WktFormatter α))
  let t'11 := Gen.iso19111.wkt.WktFormatter.end_node (α := α) formatter
  formatter := t'11
  return formatter

@[nospecialize] def Gen.iso19111.wkt.export_nonconformant_projected.once {α : Type} [Num α] (rec' : Unit → Gen.iso19111.wkt.export_bound.Cycle α) (crs : (Gen.iso19111.model.ProjectedCRS α)) (formatter : (Gen.iso19111.wkt.WktFormatter α)) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.wkt.WktFormatter α)) := do
  let mut formatter := formatter
  let db := formatter.db
  let flat := (Gen.iso19111.wkt.nonconformant_projected_2d (α := α)) crs db
  let compound_name := (Gen.iso19111.model.ProjectedCRS.name (α := α) crs) ++ " + " ++ (Gen.iso19111.model.GeodeticCRS.name (α := α) crs.base)
  let t'2 := Gen.iso19111.wkt.WktFormatter.start_node (α := α) formatter "COMPD_CS" Gen.iso19111.wkt.NodeId.Absent
  formatter := t'2
  let t'4 := Gen.iso19111.wkt.WktFormatter.add_quoted (α := α) formatter compound_name
  formatter := t'4
  let t'6 ← (rec' ()).iso19111_wkt_export_projected flat formatter
  formatter := t'6
  match crs.base with
  | Gen.iso19111.model.GeodeticCRS.Geographic base =>
    let base'8 := (Gen.iso19111.wkt.geographic_without_height (α := α)) (Gen.iso19111.model.GeographicCRS.demote_to_2d (α := α) base db)
    let t'10 ← (rec' ()).iso19111_wkt_export_geographic base'8 formatter
    formatter := t'10
  | Gen.iso19111.model.GeodeticCRS.Geocentric base =>
    let t'13 ← Gen.iso19111.wkt.export_geocentric (α := α) base formatter
    formatter := t'13
  | Gen.iso19111.model.GeodeticCRS.Spherical base =>
    let t'16 ← Gen.iso19111.wkt.export_spherical (α := α) base.identified base.datum base.ensemble base.coordinate_system formatter
    formatter := t'16
  let t'18 := Gen.iso19111.wkt.WktFormatter.end_node (α := α) formatter
  formatter := t'18
  return formatter

@[nospecialize] def Gen.iso19111.wkt.export_operation.once {α : Type} [Num α] (rec' : Unit → Gen.iso19111.wkt.export_bound.Cycle α) (operation : (Gen.iso19111.model.CoordinateOperation α)) (formatter : (Gen.iso19111.wkt.WktFormatter α)) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.wkt.WktFormatter α)) := do
  let mut formatter := formatter
  match operation with
  | Gen.iso19111.model.CoordinateOperation.Conversion conversion =>
    let t'4 := Gen.iso19111.wkt.export_conversion (α := α) conversion formatter Gen.iso19111.wkt.BaseShape.NotSphere none
    match t'4 with
    | .ok t'3 =>
      formatter := t'3
    | .error _ => pure ()
    Except.map (fun _ => ()) t'4
    return formatter
  | Gen.iso19111.model.CoordinateOperation.Transformation transformation =>
    let t'8 := (rec' ()).iso19111_wkt_export_transformation transformation formatter
    match t'8 with
    | .ok t'7 =>
      formatter := t'7
    | .error _ => pure ()
    Except.map (fun _ => ()) t'8
    return formatter
  | Gen.iso19111.model.CoordinateOperation.Concatenated concatenated =>
    let t'12 := (rec' ()).iso19111_wkt_export_concatenated concatenated formatter
    match t'12 with
    | .ok t'11 =>
      formatter := t'11
    | .error _ => pure ()
    Except.map (fun _ => ()) t'12
    return formatter

@[nospecialize] def Gen.iso19111.wkt.export_popular_visualisation_projected.once {α : Type} [Num α] (rec' : Unit → Gen.iso19111.wkt.export_bound.Cycle α) (crs : (Gen.iso19111.model.ProjectedCRS α)) (formatter : (Gen.iso19111.wkt.WktFormatter α)) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.wkt.WktFormatter α)) := do
  let mut formatter := formatter
  let t'2 := Gen.iso19111.wkt.WktFormatter.start_node (α := α) formatter "PROJCS" ((Gen.iso19111.wkt.node_from_ids (α := α)) crs.identified.identifiers)
  formatter := t'2
  let t'4 := Gen.iso19111.wkt.WktFormatter.add_quoted (α := α) formatter crs.identified.name
  formatter := t'4
  formatter := ({ formatter with towgs84 := some (Array.replicate (Int.toNat (7 : Int)) (0.0 : α)) } : (Gen.iso19111.wkt.WktFormatter α))
  let previous := formatter.output_axis
  formatter := ({ formatter with output_axis := Gen.iso19111.wkt.OutputAxisRule.No } : (Gen.iso19111.wkt.WktFormatter α))
  let mut t'5 : (Except Gen.iso19111.model.FactoryError Unit) := default
  match crs.base with
  | Gen.iso19111.model.GeodeticCRS.Geographic base =>
    let t'9 := (rec' ()).iso19111_wkt_export_geographic base formatter
    match t'9 with
    | .ok t'8 =>
      formatter := t'8
    | .error _ => pure ()
    t'5 := Except.map (fun _ => ()) t'9
  | Gen.iso19111.model.GeodeticCRS.Geocentric base =>
    let t'13 := Gen.iso19111.wkt.export_geocentric (α := α) base formatter
    match t'13 with
    | .ok t'12 =>
      formatter := t'12
    | .error _ => pure ()
    t'5 := Except.map (fun _ => ()) t'13
  | Gen.iso19111.model.GeodeticCRS.Spherical base =>
    let t'17 := Gen.iso19111.wkt.export_spherical (α := α) base.identified base.datum base.ensemble base.coordinate_system formatter
    match t'17 with
    | .ok t'16 =>
      formatter := t'16
    | .error _ => pure ()
    t'5 := Except.map (fun _ => ()) t'17
  let base := t'5
  formatter := ({ formatter with output_axis := previous } : (Gen.iso19111.wkt.WktFormatter α))
  formatter := ({ formatter with towgs84 := none } : (Gen.iso19111.wkt.WktFormatter α))
  let t'18 ← base
  let t'20 := Gen.iso19111.wkt.WktFormatter.start_node (α := α) formatter "PROJECTION" Gen.iso19111.wkt.NodeId.Absent
  formatter := t'20
  let t'22 := Gen.iso19111.wkt.WktFormatter.add_quoted (α := α) formatter "Mercator_1SP"
  formatter := t'22
  let t'24 := Gen.iso19111.wkt.WktFormatter.end_node (α := α) formatter
  formatter := t'24
  for (name, value) in #[("central_meridian", (0.0 : α)), ("scale_factor", (1.0 : α)), ("false_easting", (0.0 : α)), ("false_northing", (0.0 : α))] do
    let t'26 := Gen.iso19111.wkt.WktFormatter.start_node (α := α) formatter "PARAMETER" Gen.iso19111.wkt.NodeId.Absent
    formatter := t'26
    let t'28 := Gen.iso19111.wkt.WktFormatter.add_quoted (α := α) formatter name
    formatter := t'28
    let t'30 := Gen.iso19111.wkt.WktFormatter.add_number (α := α) formatter value
    formatter := t'30
    let t'32 := Gen.iso19111.wkt.WktFormatter.end_node (α := α) formatter
    formatter := t'32
  let axes := crs.coordinate_system.axes
  match Option.map (Gen.iso19111.model.Axis.unit' (α := α)) (Rs.getO axes 0) with
  | some unit =>
    let t'34 := Gen.iso19111.wkt.WktFormatter.export_unit (α := α) formatter unit none
    formatter := t'34
  | _ =>
    pure ()
  let previous'35 := formatter.output_axis
  if (previous'35 = Gen.iso19111.wkt.OutputAxisRule.Wkt1GdalEpsgStyle) ∧ (((Gen.iso19111.wkt.writes_wkt1_axes (α := α)) axes (Gen.iso19111.model.Conversion.method' (α := α) crs.conversion)) = true) then
    formatter := ({ formatter with output_axis := Gen.iso19111.wkt.OutputAxisRule.Yes } : (Gen.iso19111.wkt.WktFormatter α))
  let t'37 := Gen.iso19111.wkt.export_cs (α := α) (Gen.iso19111.model.CoordinateSystem.Cartesian crs.coordinate_system) formatter
  formatter := t'37
  formatter := ({ formatter with output_axis := previous'35 } : (Gen.iso19111.wkt.WktFormatter α))
  match ((Gen.iso19111.wkt.projected_proj4_extension (α := α)) crs).or (Gen.iso19111.model.ProjectedCRS.wkt1_extension_proj4 (α := α) crs) with
  | some text =>
    let t'39 := Gen.iso19111.wkt.WktFormatter.start_node (α := α) formatter "EXTENSION" Gen.iso19111.wkt.NodeId.Absent
    formatter := t'39
    let t'41 := Gen.iso19111.wkt.WktFormatter.add_quoted (α := α) formatter "PROJ4"
    formatter := t'41
    let t'43 := Gen.iso19111.wkt.WktFormatter.add_quoted (α := α) formatter text
    formatter := t'43
    let t'45 := Gen.iso19111.wkt.WktFormatter.end_node (α := α) formatter
    formatter := t'45
  | _ =>
    pure ()
  let t'47 := Gen.iso19111.wkt.WktFormatter.base_usage (α := α) formatter crs.identified
  formatter := t'47
  let t'49 := Gen.iso19111.wkt.WktFormatter.end_node (α := α) formatter
  formatter := t'49
  return formatter

@[nospecialize] def Gen.iso19111.wkt.export_projected.once {α : Type} [Num α] (rec' : Unit → Gen.iso19111.wkt.export_bound.Cycle α) (crs : (Gen.iso19111.model.ProjectedCRS α)) (formatter : (Gen.iso19111.wkt.WktFormatter α)) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.wkt.WktFormatter α)) := do
  let mut formatter := formatter
  match (Gen.iso19111.wkt.esri_projected_text (α := α)) crs formatter with
  | some text =>
    let t'1 ← (Gen.iso19111.wkt_import.WktNode.create_from (α := α)) text
    let node := t'1
    let t'3 := Gen.iso19111.wkt.WktFormatter.ingest_node (α := α) formatter node
    formatter := t'3
    return formatter
  | _ =>
    pure ()
  let axes := crs.coordinate_system.axes
  if ((Int.ofNat axes.size) = (3 : Int)) ∧ (¬ ((formatter.wkt2 = true) ∧ (formatter.keywords_2019 = true))) then
    if (¬ (formatter.wkt2 = true)) ∧ (¬ (formatter.esri = true)) then
      if crs.identified.allow_non_conformant_wkt1 = true then
        let t'6 := (rec' ()).iso19111_wkt_export_nonconformant_projected crs formatter
        match t'6 with
        | .ok t'5 =>
          formatter := t'5
        | .error _ => pure ()
        Except.map (fun _ => ()) t'6
        return formatter
      match crs.identified.original_compound with
      | some compound =>
        let t'10 := (rec' ()).iso19111_wkt_export_compound compound formatter
        match t'10 with
        | .ok t'9 =>
          formatter := t'9
        | .error _ => pure ()
        Except.map (fun _ => ()) t'10
        return formatter
      | _ =>
        pure ()
      if formatter.allow_ellipsoidal_height = true then
        let t'14 := (rec' ()).iso19111_wkt_export_projected_ellipsoidal_height crs formatter
        match t'14 with
        | .ok t'13 =>
          formatter := t'13
        | .error _ => pure ()
        Except.map (fun _ => ()) t'14
        return formatter
    let mut t'15 : Bool := formatter.esri
    if t'15 then
      let (t'16, t'17) ← (rec' ()).iso19111_wkt_export_esri_projected_3d crs formatter
      formatter := t'17
      t'15 := t'16
    if t'15 = true then
      return formatter
    throw (Gen.iso19111.model.FactoryError.Format "a projected 3D CRS can only be exported as WKT2:2019")
  if ((¬ (formatter.wkt2 = true)) ∧ (¬ (formatter.esri = true))) ∧ ((Rs.startsWith crs.identified.name (Rs.pStr "Popular Visualisation CRS / Mercator")) = true) then
    let t'20 := (rec' ()).iso19111_wkt_export_popular_visualisation_projected crs formatter
    match t'20 with
    | .ok t'19 =>
      formatter := t'19
    | .error _ => pure ()
    Except.map (fun _ => ()) t'20
    return formatter
  if (formatter.esri = true) ∧ (((Gen.iso19111.wkt.loses_authalic_sphere (α := α)) crs) = true) then
    throw (Gen.iso19111.model.FactoryError.Format "WKT1:ESRI cannot tell the Lambert azimuthal equal-area projection of the authalic sphere (EPSG:1027) from the one of the ellipsoid")
  let keyword := if formatter.wkt2 = true then "PROJCRS" else "PROJCS"
  let mut name := crs.identified.name
  if formatter.esri = true then
    name := (Gen.iso19111.wkt.esri_projected_name (α := α)) crs.identified formatter
  else
    if (¬ (formatter.wkt2 = true)) ∧ (crs.identified.deprecated = true) then
      name := name ++ " (deprecated)"
  let t'22 := Gen.iso19111.wkt.WktFormatter.start_node (α := α) formatter keyword ((Gen.iso19111.wkt.node_from_ids (α := α)) crs.identified.identifiers)
  formatter := t'22
  let t'24 := Gen.iso19111.wkt.WktFormatter.add_quoted (α := α) formatter name
  formatter := t'24
  let angular := (Gen.iso19111.wkt.base_angular_unit (α := α)) crs.base
  if formatter.wkt2 = true then
    let base_keyword := if (formatter.keywords_2019 = true) ∧ ((match crs.base with | Gen.iso19111.model.GeodeticCRS.Geographic _ => true | _ => false) = true) then "BASEGEOGCRS" else "BASEGEODCRS"
    let base_has_id := formatter.keywords_2019 && (!(Gen.iso19111.model.GeodeticCRS.identifiers (α := α) crs.base).isEmpty)
    let t'26 := Gen.iso19111.wkt.WktFormatter.start_node (α := α) formatter base_keyword (if base_has_id = true then Gen.iso19111.wkt.NodeId.Present else Gen.iso19111.wkt.NodeId.Absent)
    formatter := t'26
    let t'28 := Gen.iso19111.wkt.WktFormatter.add_quoted (α := α) formatter (Gen.iso19111.model.GeodeticCRS.name (α := α) crs.base)
    formatter := t'28
    let t'30 := Gen.iso19111.wkt.export_base_datum (α := α) crs.base formatter
    formatter := t'30
    if formatter.omit_parameter_unit_if_axis = true then
      let t'32 := Gen.iso19111.wkt.WktFormatter.export_unit (α := α) formatter angular none
      formatter := t'32
    match Gen.iso19111.model.GeodeticCRS.prime_meridian (α := α) crs.base with
    | some meridian =>
      formatter := ({ formatter with axis_angular := formatter.axis_angular.push angular } : (Gen.iso19111.wkt.WktFormatter α))
      let t'35 := Gen.iso19111.wkt.export_prime_meridian (α := α) meridian formatter
      formatter := t'35
      let t'36 := formatter.axis_angular.back?
      formatter := ({ formatter with axis_angular := formatter.axis_angular.pop } : (Gen.iso19111.wkt.WktFormatter α))
    | _ =>
      pure ()
    if (formatter.keywords_2019 = true) ∧ (¬ ((formatter.id_on_top_only = true) ∧ (((Gen.iso19111.wkt.top_has_id (α := α)) formatter) = true))) then
      formatter := ({ formatter with output_id := formatter.output_id.push true } : (Gen.iso19111.wkt.WktFormatter α))
      let t'39 := Gen.iso19111.wkt.WktFormatter.format_ids (α := α) formatter (Gen.iso19111.model.GeodeticCRS.identifiers (α := α) crs.base)
      formatter := t'39
      let t'40 := formatter.output_id.back?
      formatter := ({ formatter with output_id := formatter.output_id.pop } : (Gen.iso19111.wkt.WktFormatter α))
    let t'42 := Gen.iso19111.wkt.WktFormatter.end_node (α := α) formatter
    formatter := t'42
  else
    let previous := formatter.output_axis
    formatter := ({ formatter with output_axis := Gen.iso19111.wkt.OutputAxisRule.No } : (Gen.iso19111.wkt.WktFormatter α))
    match crs.base with
    | Gen.iso19111.model.GeodeticCRS.Geographic base =>
      let t'45 ← (rec' ()).iso19111_wkt_export_geographic base formatter
      formatter := t'45
    | Gen.iso19111.model.GeodeticCRS.Geocentric base =>
      let t'48 ← Gen.iso19111.wkt.export_geocentric (α := α) base formatter
      formatter := t'48
    | Gen.iso19111.model.GeodeticCRS.Spherical crs'49 =>
      let t'52 ← Gen.iso19111.wkt.export_spherical (α := α) crs'49.identified crs'49.datum crs'49.ensemble crs'49.coordinate_system formatter
      formatter := t'52
    formatter := ({ formatter with output_axis := previous } : (Gen.iso19111.wkt.WktFormatter α))
  match Option.map (Gen.iso19111.model.Axis.unit' (α := α)) (Rs.getO axes 0) with
  | some linear =>
    formatter := ({ formatter with axis_linear := formatter.axis_linear.push linear } : (Gen.iso19111.wkt.WktFormatter α))
  | _ =>
    pure ()
  formatter := ({ formatter with axis_angular := formatter.axis_angular.push angular } : (Gen.iso19111.wkt.WktFormatter α))
  let base_shape := if ((Option.map (Gen.iso19111.model.Ellipsoid.is_sphere (α := α)) (Gen.iso19111.model.GeodeticCRS.ellipsoid (α := α) crs.base)).getD false) = true then Gen.iso19111.wkt.BaseShape.Sphere else Gen.iso19111.wkt.BaseShape.NotSphere
  let owner := ({ name := crs.identified.name, squared_eccentricity := Option.map (Gen.iso19111.esri_parammap.squared_eccentricity (α := α)) (Gen.iso19111.model.GeodeticCRS.ellipsoid (α := α) crs.base) } : (Gen.iso19111.wkt.OwnerCrs α))
  let t'54 ← Gen.iso19111.wkt.export_conversion (α := α) crs.conversion formatter base_shape (some owner)
  formatter := t'54
  let t'55 := formatter.axis_angular.back?
  formatter := ({ formatter with axis_angular := formatter.axis_angular.pop } : (Gen.iso19111.wkt.WktFormatter α))
  let t'56 := formatter.axis_linear.back?
  formatter := ({ formatter with axis_linear := formatter.axis_linear.pop } : (Gen.iso19111.wkt.WktFormatter α))
  if ¬ (formatter.wkt2 = true) then
    match Option.map (Gen.iso19111.model.Axis.unit' (α := α)) (Rs.getO axes 0) with
    | some unit =>
      let t'58 := Gen.iso19111.wkt.WktFormatter.export_unit (α := α) formatter unit none
      formatter := t'58
    | _ =>
      pure ()
  let previous := formatter.output_axis
  if (previous = Gen.iso19111.wkt.OutputAxisRule.Wkt1GdalEpsgStyle) ∧ (((Gen.iso19111.wkt.writes_wkt1_axes (α := α)) axes (Gen.iso19111.model.Conversion.method' (α := α) crs.conversion)) = true) then
    formatter := ({ formatter with output_axis := Gen.iso19111.wkt.OutputAxisRule.Yes } : (Gen.iso19111.wkt.WktFormatter α))
  let t'60 := Gen.iso19111.wkt.export_cs (α := α) (Gen.iso19111.model.CoordinateSystem.Cartesian crs.coordinate_system) formatter
  formatter := t'60
  formatter := ({ formatter with output_axis := previous } : (Gen.iso19111.wkt.WktFormatter α))
  if (¬ (formatter.wkt2 = true)) ∧ (¬ (formatter.esri = true)) then
    match ((Gen.iso19111.wkt.projected_proj4_extension (α := α)) crs).or (Gen.iso19111.model.ProjectedCRS.wkt1_extension_proj4 (α := α) crs) with
    | some extension =>
      let t'62 := Gen.iso19111.wkt.WktFormatter.start_node (α := α) formatter "EXTENSION" Gen.iso19111.wkt.NodeId.Absent
      formatter := t'62
      let t'64 := Gen.iso19111.wkt.WktFormatter.add_quoted (α := α) formatter "PROJ4"
      formatter := t'64
      let t'66 := Gen.iso19111.wkt.WktFormatter.add_quoted (α := α) formatter extension
      formatter := t'66
      let t'68 := Gen.iso19111.wkt.WktFormatter.end_node (α := α) formatter
      formatter := t'68
    | _ =>
      pure ()
  let t'70 := Gen.iso19111.wkt.WktFormatter.base_usage (α := α) formatter crs.identified
  formatter := t'70
  let t'72 := Gen.iso19111.wkt.WktFormatter.end_node (α := α) formatter
  formatter := t'72
  return formatter

@[nospecialize] def Gen.iso19111.wkt.export_projected_ellipsoidal_height.once {α : Type} [Num α] (rec' : Unit → Gen.iso19111.wkt.export_bound.Cycle α) (crs : (Gen.iso19111.model.ProjectedCRS α)) (formatter : (Gen.iso19111.wkt.WktFormatter α)) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.wkt.WktFormatter α)) := do
  let mut formatter := formatter
  let mut flat := Gen.iso19111.model.ProjectedCRS.demote_to_2d (α := α) crs formatter.db
  match formatter.db with
  | some db =>
    let found := Gen.iso19111.model.ProjectedCRS.identify_with (α := α) flat (some ((Gen.iso19111.factory.AuthorityFactory.create (α := α)) db "EPSG"))
    if ((Int.ofNat found.size) = (1 : Int)) ∧ ((Rs.idx found (0 : Int)).2 = (100 : Int)) then
      match (Rs.idx found (0 : Int)).1 with
      | Gen.iso19111.model.Crs.Projected official =>
        flat := official
      | _ =>
        pure ()
  | _ =>
    pure ()
  let some height := Rs.getO crs.coordinate_system.axes (2 : Int)
    | throw (Gen.iso19111.model.FactoryError.Format "a projected 3D CRS has no ellipsoidal height axis")
  let vertical_name := "Ellipsoid (" ++ (Gen.iso19111.model.UnitOfMeasure.name' (α := α) (Gen.iso19111.model.Axis.unit' (α := α) height)) ++ ")"
  let compound_name := (Gen.iso19111.model.ProjectedCRS.name (α := α) flat) ++ " + " ++ vertical_name
  let vertical : (Gen.iso19111.model.VerticalCRS α) := ({ identified := (Gen.iso19111.model.Identified.named (α := α)) vertical_name, datum := some ({ realization_method := none, identified := (Gen.iso19111.model.Identified.named (α := α)) "Ellipsoid", wkt1_type := "2002", frame_epoch := none, deformation_model := none } : (Gen.iso19111.model.VerticalReferenceFrame α)), ensemble := none, coordinate_system := ({ identified := Gen.iso19111.model.Identified.default' (α := α), axis := height } : (Gen.iso19111.model.VerticalCS α)), geoid_models := #[] } : (Gen.iso19111.model.VerticalCRS α))
  let t'6 := Gen.iso19111.wkt.WktFormatter.start_node (α := α) formatter "COMPD_CS" Gen.iso19111.wkt.NodeId.Absent
  formatter := t'6
  let t'8 := Gen.iso19111.wkt.WktFormatter.add_quoted (α := α) formatter compound_name
  formatter := t'8
  let t'10 ← (rec' ()).iso19111_wkt_export_projected flat formatter
  formatter := t'10
  let t'12 ← Gen.iso19111.wkt.export_vertical (α := α) vertical formatter
  formatter := t'12
  let t'14 := Gen.iso19111.wkt.WktFormatter.end_node (α := α) formatter
  formatter := t'14
  return formatter

@[nospecialize] def Gen.iso19111.wkt.export_source_and_target.once {α : Type} [Num α] (rec' : Unit → Gen.iso19111.wkt.export_bound.Cycle α) (source : (Option (Gen.iso19111.model.Crs α))) (target : (Option (Gen.iso19111.model.Crs α))) (usage_disabled : Int) (formatter : (Gen.iso19111.wkt.WktFormatter α)) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.wkt.WktFormatter α)) := do
  let mut formatter := formatter
  let can_export_id := (formatter.wkt2 && formatter.keywords_2019) && (!(formatter.id_on_top_only && ((Gen.iso19111.wkt.top_has_id (α := α)) formatter)))
  formatter := ({ formatter with usage_disabled := formatter.usage_disabled + usage_disabled } : (Gen.iso19111.wkt.WktFormatter α))
  let mut result := .ok ()
  for (keyword, crs) in #[("SOURCECRS", source), ("TARGETCRS", target)] do
    let some crs'1 := crs
      | continue
    let t'4 := Gen.iso19111.wkt.WktFormatter.start_node (α := α) formatter keyword Gen.iso19111.wkt.NodeId.Absent
    formatter := t'4
    let fake_no_id := can_export_id && (!(Gen.iso19111.model.Crs.identifiers (α := α) crs'1).isEmpty)
    if fake_no_id = true then
      formatter := ({ formatter with stack_has_id := formatter.stack_has_id.push false } : (Gen.iso19111.wkt.WktFormatter α))
    let t'7 := (rec' ()).iso19111_wkt_export_crs crs'1 formatter
    match t'7 with
    | .ok t'6 =>
      formatter := t'6
    | .error _ => pure ()
    result := Except.map (fun _ => ()) t'7
    if fake_no_id = true then
      let t'8 := formatter.stack_has_id.back?
      formatter := ({ formatter with stack_has_id := formatter.stack_has_id.pop } : (Gen.iso19111.wkt.WktFormatter α))
    let t'10 := Gen.iso19111.wkt.WktFormatter.end_node (α := α) formatter
    formatter := t'10
    if result.toOption.isNone = true then
      break
  formatter := ({ formatter with usage_disabled := formatter.usage_disabled - usage_disabled } : (Gen.iso19111.wkt.WktFormatter α))
  result
  return formatter

@[nospecialize] def Gen.iso19111.wkt.export_transformation.once {α : Type} [Num α] (rec' : Unit → Gen.iso19111.wkt.export_bound.Cycle α) (transformation : (Gen.iso19111.model.Transformation α)) (formatter : (Gen.iso19111.wkt.WktFormatter α)) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.wkt.WktFormatter α)) := do
  let mut formatter := formatter
  if ((Gen.iso19111.model.Transformation.is_point_motion (α := α) transformation) = true) ∧ (¬ ((formatter.wkt2 = true) ∧ (formatter.keywords_2019 = true))) then
    throw (Gen.iso19111.model.FactoryError.Format "Transformation can only be exported to WKT2:2019")
  if ¬ (formatter.wkt2 = true) then
    throw (Gen.iso19111.model.FactoryError.Format "Transformation can only be exported to WKT2")
  match Gen.iso19111.model.Transformation.approximate_inverse (α := α) transformation with
  | some approximate =>
    let t'4 := (rec' ()).iso19111_wkt_export_transformation approximate formatter
    match t'4 with
    | .ok t'3 =>
      formatter := t'3
    | .error _ => pure ()
    Except.map (fun _ => ()) t'4
    return formatter
  | _ =>
    pure ()
  let keyword := if formatter.abridged = true then "ABRIDGEDTRANSFORMATION" else (if transformation.point_motion = true then "POINTMOTIONOPERATION" else "COORDINATEOPERATION")
  let t'7 := Gen.iso19111.wkt.WktFormatter.start_node (α := α) formatter keyword ((Gen.iso19111.wkt.node_from_ids (α := α)) transformation.identified.identifiers)
  formatter := t'7
  let t'9 := Gen.iso19111.wkt.WktFormatter.add_quoted (α := α) formatter (Gen.iso19111.model.Transformation.name (α := α) transformation)
  formatter := t'9
  if formatter.keywords_2019 = true then
    match transformation.version with
    | some version =>
      let t'12 := Gen.iso19111.wkt.WktFormatter.start_node (α := α) formatter "VERSION" Gen.iso19111.wkt.NodeId.Absent
      formatter := t'12
      let t'14 := Gen.iso19111.wkt.WktFormatter.add_quoted (α := α) formatter version
      formatter := t'14
      let t'16 := Gen.iso19111.wkt.WktFormatter.end_node (α := α) formatter
      formatter := t'16
    | _ =>
      pure ()
  if ¬ (formatter.abridged = true) then
    let target := if transformation.point_motion = true then none else transformation.target
    let t'19 ← (rec' ()).iso19111_wkt_export_source_and_target transformation.source target (if (!transformation.identified.domains.isEmpty) then (1 : Int) else 0) formatter
    formatter := t'19
  if transformation.inverted = true then
    let t'21 ← Gen.iso19111.wkt.export_method (α := α) (Gen.iso19111.model.OperationMethod.inverse (α := α) transformation.method) formatter
    formatter := t'21
  else
    let t'23 ← Gen.iso19111.wkt.export_method (α := α) transformation.method formatter
    formatter := t'23
  for parameter in transformation.parameters do
    let t'25 ← Gen.iso19111.wkt.export_parameter (α := α) parameter formatter
    formatter := t'25
  if formatter.abridged = true then
    let t'27 ← Gen.iso19111.wkt.export_interpolation_parameter (α := α) transformation formatter
    formatter := t'27
  else
    match transformation.interpolation with
    | some interpolation =>
      if ¬ (transformation.point_motion = true) then
        let t'30 := Gen.iso19111.wkt.WktFormatter.start_node (α := α) formatter "INTERPOLATIONCRS" Gen.iso19111.wkt.NodeId.Absent
        formatter := t'30
        let t'32 ← (rec' ()).iso19111_wkt_export_crs interpolation formatter
        formatter := t'32
        let t'34 := Gen.iso19111.wkt.WktFormatter.end_node (α := α) formatter
        formatter := t'34
    | _ =>
      pure ()
  if ¬ (formatter.abridged = true) then
    match transformation.accuracy with
    | some accuracy =>
      let t'38 := Gen.iso19111.wkt.WktFormatter.start_node (α := α) formatter "OPERATIONACCURACY" Gen.iso19111.wkt.NodeId.Absent
      formatter := t'38
      match transformation.accuracy_text with
      | some text =>
        let t'41 := Gen.iso19111.wkt.WktFormatter.add_raw (α := α) formatter text
        formatter := t'41
      | none =>
        let t'44 := Gen.iso19111.wkt.WktFormatter.add_number (α := α) formatter accuracy
        formatter := t'44
      let t'46 := Gen.iso19111.wkt.WktFormatter.end_node (α := α) formatter
      formatter := t'46
    | _ =>
      pure ()
  let t'49 := Gen.iso19111.wkt.WktFormatter.base_usage (α := α) formatter transformation.identified
  formatter := t'49
  let t'51 := Gen.iso19111.wkt.WktFormatter.end_node (α := α) formatter
  formatter := t'51
  return formatter

@[nospecialize] def Gen.iso19111.wkt.export_bound.deep {α : Type} [Num α] (n : Nat) : Unit → Gen.iso19111.wkt.export_bound.Cycle α :=
  match n with
  | 0 => fun _ => {
      iso19111_wkt_export_bound := fun crs formatter => default
      iso19111_wkt_export_compound := fun crs formatter => default
      iso19111_wkt_export_concatenated := fun concatenated formatter => default
      iso19111_wkt_export_concatenated_body := fun concatenated source target formatter => default
      iso19111_wkt_export_crs := fun crs formatter => default
      iso19111_wkt_export_ellipsoidal_height_compound := fun crs formatter => default
      iso19111_wkt_export_esri_geographic_3d_as_vertcs := fun crs formatter => default
      iso19111_wkt_export_esri_projected_3d := fun crs formatter => default
      iso19111_wkt_export_geographic := fun crs formatter => default
      iso19111_wkt_export_nonconformant_geographic := fun crs formatter => default
      iso19111_wkt_export_nonconformant_projected := fun crs formatter => default
      iso19111_wkt_export_operation := fun operation formatter => default
      iso19111_wkt_export_popular_visualisation_projected := fun crs formatter => default
      iso19111_wkt_export_projected := fun crs formatter => default
      iso19111_wkt_export_projected_ellipsoidal_height := fun crs formatter => default
      iso19111_wkt_export_source_and_target := fun source target usage_disabled formatter => default
      iso19111_wkt_export_transformation := fun transformation formatter => default
    }
  | n + 1 => fun _ => {
      iso19111_wkt_export_bound := fun crs formatter => Gen.iso19111.wkt.export_bound.once (α := α) (Gen.iso19111.wkt.export_bound.deep (α := α) n) crs formatter
      iso19111_wkt_export_compound := fun crs formatter => Gen.iso19111.wkt.export_compound.once (α := α) (Gen.iso19111.wkt.export_bound.deep (α := α) n) crs formatter
      iso19111_wkt_export_concatenated := fun concatenated formatter => Gen.iso19111.wkt.export_concatenated.once (α := α) (Gen.iso19111.wkt.export_bound.deep (α := α) n) concatenated formatter
      iso19111_wkt_export_concatenated_body := fun concatenated source target formatter => Gen.iso19111.wkt.export_concatenated_body.once (α := α) (Gen.iso19111.wkt.export_bound.deep (α := α) n) concatenated source target formatter
      iso19111_wkt_export_crs := fun crs formatter => Gen.iso19111.wkt.export_crs.once (α := α) (Gen.iso19111.wkt.export_bound.deep (α := α) n) crs formatter
      iso19111_wkt_export_ellipsoidal_height_compound := fun crs formatter => Gen.iso19111.wkt.export_ellipsoidal_height_compound.once (α := α) (Gen.iso19111.wkt.export_bound.deep (α := α) n) crs formatter
      iso19111_wkt_export_esri_geographic_3d_as_vertcs := fun crs formatter => Gen.iso19111.wkt.export_esri_geographic_3d_as_vertcs.once (α := α) (Gen.iso19111.wkt.export_bound.deep (α := α) n) crs formatter
      iso19111_wkt_export_esri_projected_3d := fun crs formatter => Gen.iso19111.wkt.export_esri_projected_3d.once (α := α) (Gen.iso19111.wkt.export_bound.deep (α := α) n) crs formatter
      iso19111_wkt_export_geographic := fun crs formatter => Gen.iso19111.wkt.export_geographic.once (α := α) (Gen.iso19111.wkt.export_bound.deep (α := α) n) crs formatter
      iso19111_wkt_export_nonconformant_geographic := fun crs formatter => Gen.iso19111.wkt.export_nonconformant_geographic.once (α := α) (Gen.iso19111.wkt.export_bound.deep (α := α) n) crs formatter
      iso19111_wkt_export_nonconformant_projected := fun crs formatter => Gen.iso19111.wkt.export_nonconformant_projected.once (α := α) (Gen.iso19111.wkt.export_bound.deep (α := α) n) crs formatter
      iso19111_wkt_export_operation := fun operation formatter => Gen.iso19111.wkt.export_operation.once (α := α) (Gen.iso19111.wkt.export_bound.deep (α := α) n) operation formatter
      iso19111_wkt_export_popular_visualisation_projected := fun crs formatter => Gen.iso19111.wkt.export_popular_visualisation_projected.once (α := α) (Gen.iso19111.wkt.export_bound.deep (α := α) n) crs formatter
      iso19111_wkt_export_projected := fun crs formatter => Gen.iso19111.wkt.export_projected.once (α := α) (Gen.iso19111.wkt.export_bound.deep (α := α) n) crs formatter
      iso19111_wkt_export_projected_ellipsoidal_height := fun crs formatter => Gen.iso19111.wkt.export_projected_ellipsoidal_height.once (α := α) (Gen.iso19111.wkt.export_bound.deep (α := α) n) crs formatter
      iso19111_wkt_export_source_and_target := fun source target usage_disabled formatter => Gen.iso19111.wkt.export_source_and_target.once (α := α) (Gen.iso19111.wkt.export_bound.deep (α := α) n) source target usage_disabled formatter
      iso19111_wkt_export_transformation := fun transformation formatter => Gen.iso19111.wkt.export_transformation.once (α := α) (Gen.iso19111.wkt.export_bound.deep (α := α) n) transformation formatter
    }

@[nospecialize] def Gen.iso19111.wkt.export_bound {α : Type} [Num α] (crs : (Gen.iso19111.model.BoundCRS α)) (formatter : (Gen.iso19111.wkt.WktFormatter α)) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.wkt.WktFormatter α)) :=
  Gen.iso19111.wkt.export_bound.once (α := α) (Gen.iso19111.wkt.export_bound.deep (α := α) Rs.loopFuel) crs formatter

@[nospecialize] def Gen.iso19111.wkt.export_compound {α : Type} [Num α] (crs : (Gen.iso19111.model.CompoundCRS α)) (formatter : (Gen.iso19111.wkt.WktFormatter α)) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.wkt.WktFormatter α)) :=
  Gen.iso19111.wkt.export_compound.once (α := α) (Gen.iso19111.wkt.export_bound.deep (α := α) Rs.loopFuel) crs formatter

@[nospecialize] def Gen.iso19111.wkt.export_concatenated {α : Type} [Num α] (concatenated : (Gen.iso19111.model.ConcatenatedOperation α)) (formatter : (Gen.iso19111.wkt.WktFormatter α)) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.wkt.WktFormatter α)) :=
  Gen.iso19111.wkt.export_concatenated.once (α := α) (Gen.iso19111.wkt.export_bound.deep (α := α) Rs.loopFuel) concatenated formatter

@[nospecialize] def Gen.iso19111.wkt.export_concatenated_body {α : Type} [Num α] (concatenated : (Gen.iso19111.model.ConcatenatedOperation α)) (source : (Gen.iso19111.model.Crs α)) (target : (Gen.iso19111.model.Crs α)) (formatter : (Gen.iso19111.wkt.WktFormatter α)) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.wkt.WktFormatter α)) :=
  Gen.iso19111.wkt.export_concatenated_body.once (α := α) (Gen.iso19111.wkt.export_bound.deep (α := α) Rs.loopFuel) concatenated source target formatter

@[nospecialize] def Gen.iso19111.wkt.export_crs {α : Type} [Num α] (crs : (Gen.iso19111.model.Crs α)) (formatter : (Gen.iso19111.wkt.WktFormatter α)) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.wkt.WktFormatter α)) :=
  Gen.iso19111.wkt.export_crs.once (α := α) (Gen.iso19111.wkt.export_bound.deep (α := α) Rs.loopFuel) crs formatter

@[nospecialize] def Gen.iso19111.wkt.export_ellipsoidal_height_compound {α : Type} [Num α] (crs : (Gen.iso19111.model.GeographicCRS α)) (formatter : (Gen.iso19111.wkt.WktFormatter α)) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.wkt.WktFormatter α)) :=
  Gen.iso19111.wkt.export_ellipsoidal_height_compound.once (α := α) (Gen.iso19111.wkt.export_bound.deep (α := α) Rs.loopFuel) crs formatter

@[nospecialize] def Gen.iso19111.wkt.export_esri_geographic_3d_as_vertcs {α : Type} [Num α] (crs : (Gen.iso19111.model.GeographicCRS α)) (formatter : (Gen.iso19111.wkt.WktFormatter α)) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.wkt.WktFormatter α)) :=
  Gen.iso19111.wkt.export_esri_geographic_3d_as_vertcs.once (α := α) (Gen.iso19111.wkt.export_bound.deep (α := α) Rs.loopFuel) crs formatter

@[nospecialize] def Gen.iso19111.wkt.export_esri_projected_3d {α : Type} [Num α] (crs : (Gen.iso19111.model.ProjectedCRS α)) (formatter : (Gen.iso19111.wkt.WktFormatter α)) : (Except Gen.iso19111.model.FactoryError (Bool × (Gen.iso19111.wkt.WktFormatter α))) :=
  Gen.iso19111.wkt.export_esri_projected_3d.once (α := α) (Gen.iso19111.wkt.export_bound.deep (α := α) Rs.loopFuel) crs formatter

@[nospecialize] def Gen.iso19111.wkt.export_geographic {α : Type} [Num α] (crs : (Gen.iso19111.model.GeographicCRS α)) (formatter : (Gen.iso19111.wkt.WktFormatter α)) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.wkt.WktFormatter α)) :=
  Gen.iso19111.wkt.export_geographic.once (α := α) (Gen.iso19111.wkt.export_bound.deep (α := α) Rs.loopFuel) crs formatter

@[nospecialize] def Gen.iso19111.wkt.export_nonconformant_geographic {α : Type} [Num α] (crs : (Gen.iso19111.model.GeographicCRS α)) (formatter : (Gen.iso19111.wkt.WktFormatter α)) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.wkt.WktFormatter α)) :=
  Gen.iso19111.wkt.export_nonconformant_geographic.once (α := α) (Gen.iso19111.wkt.export_bound.deep (α := α) Rs.loopFuel) crs formatter

@[nospecialize] def Gen.iso19111.wkt.export_nonconformant_projected {α : Type} [Num α] (crs : (Gen.iso19111.model.ProjectedCRS α)) (formatter : (Gen.iso19111.wkt.WktFormatter α)) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.wkt.WktFormatter α)) :=
  Gen.iso19111.wkt.export_nonconformant_projected.once (α := α) (Gen.iso19111.wkt.export_bound.deep (α := α) Rs.loopFuel) crs formatter

@[nospecialize] def Gen.iso19111.wkt.export_operation {α : Type} [Num α] (operation : (Gen.iso19111.model.CoordinateOperation α)) (formatter : (Gen.iso19111.wkt.WktFormatter α)) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.wkt.WktFormatter α)) :=
  Gen.iso19111.wkt.export_operation.once (α := α) (Gen.iso19111.wkt.export_bound.deep (α := α) Rs.loopFuel) operation formatter

@[nospecialize] def Gen.iso19111.wkt.export_popular_visualisation_projected {α : Type} [Num α] (crs : (Gen.iso19111.model.ProjectedCRS α)) (formatter : (Gen.iso19111.wkt.WktFormatter α)) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.wkt.WktFormatter α)) :=
  Gen.iso19111.wkt.export_popular_visualisation_projected.once (α := α) (Gen.iso19111.wkt.export_bound.deep (α := α) Rs.loopFuel) crs formatter

@[nospecialize] def Gen.iso19111.wkt.export_projected {α : Type} [Num α] (crs : (Gen.iso19111.model.ProjectedCRS α)) (formatter : (Gen.iso19111.wkt.WktFormatter α)) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.wkt.WktFormatter α)) :=
  Gen.iso19111.wkt.export_projected.once (α := α) (Gen.iso19111.wkt.export_bound.deep (α := α) Rs.loopFuel) crs formatter

@[nospecialize] def Gen.iso19111.wkt.export_projected_ellipsoidal_height {α : Type} [Num α] (crs : (Gen.iso19111.model.ProjectedCRS α)) (formatter : (Gen.iso19111.wkt.WktFormatter α)) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.wkt.WktFormatter α)) :=
  Gen.iso19111.wkt.export_projected_ellipsoidal_height.once (α := α) (Gen.iso19111.wkt.export_bound.deep (α := α) Rs.loopFuel) crs formatter

@[nospecialize] def Gen.iso19111.wkt.export_source_and_target {α : Type} [Num α] (source : (Option (Gen.iso19111.model.Crs α))) (target : (Option (Gen.iso19111.model.Crs α))) (usage_disabled : Int) (formatter : (Gen.iso19111.wkt.WktFormatter α)) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.wkt.WktFormatter α)) :=
  Gen.iso19111.wkt.export_source_and_target.once (α := α) (Gen.iso19111.wkt.export_bound.deep (α := α) Rs.loopFuel) source target usage_disabled formatter

@[nospecialize] def Gen.iso19111.wkt.export_transformation {α : Type} [Num α] (transformation : (Gen.iso19111.model.Transformation α)) (formatter : (Gen.iso19111.wkt.WktFormatter α)) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.wkt.WktFormatter α)) :=
  Gen.iso19111.wkt.export_transformation.once (α := α) (Gen.iso19111.wkt.export_bound.deep (α := α) Rs.loopFuel) transformation formatter

end ProjModel
