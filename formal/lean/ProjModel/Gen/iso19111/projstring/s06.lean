-- Written by formal/extract from src/iso19111/projstring.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.iso19111.bound_export.s05
import ProjModel.Gen.iso19111.buildop.s00
import ProjModel.Gen.iso19111.model.s00
import ProjModel.Gen.iso19111.model.s01
import ProjModel.Gen.iso19111.model.s03
import ProjModel.Gen.iso19111.pipeline.s00
import ProjModel.Gen.iso19111.pipeline.s01
import ProjModel.Gen.iso19111.projfam.s05
import ProjModel.Gen.iso19111.projstring.s00
import ProjModel.Gen.iso19111.projstring.s02
import ProjModel.Gen.iso19111.projstring.s04
import ProjModel.Gen.iso19111.transform_export.s02

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

def Gen.iso19111.projstring.krovak_from_pipeline {α : Type} [Num α] (tokens : (Array (String × String))) : (Except Gen.iso19111.model.FactoryError (Option (Gen.iso19111.model.Crs α))) := do
  let mut steps : (Array (Array (String × String))) := #[]
  let mut current : (Option (Array (String × String))) := none
  for (key, value) in tokens do
    if key = "step" then
      let t'1 := current
      current := none
      match t'1 with
      | some step =>
        steps := steps.push step
      | _ =>
        pure ()
      current := some #[]
      continue
    match current with
    | some step =>
      let mut step := step
      step := step.push (key, value)
      current := some step
    | _ =>
      pure ()
  match current with
  | some step =>
    steps := steps.push step
  | _ =>
    pure ()
  if steps.isEmpty = true then
    return none
  let mut projection : (Option (Array (String × String))) := none
  let mut swap_to_south_west := false
  for step in steps do
    let name := (Gen.iso19111.projstring.token (α := α)) step "proj"
    if ((Gen.iso19111.projstring.is_degree_radian_convert (α := α)) step) = true then
      continue
    if ((Gen.iso19111.projstring.is_south_west_swap (α := α)) step) = true then
      if swap_to_south_west = true then
        return none
      swap_to_south_west := true
      continue
    if (match name with | "krovak" | "mod_krovak" => true | _ => false) = true then
      if projection.isSome = true then
        return none
      projection := some step
      continue
    return none
  let some projection'8 := projection
    | return none
  let mut projection'8 := projection'8
  if (swap_to_south_west = true) ∧ (((Gen.iso19111.projstring.token (α := α)) projection'8 "axis").isEmpty = true) then
    projection'8 := projection'8.push ("axis", "swu")
  let t'9 ← (Gen.iso19111.projstring.projected_from_proj_string (α := α)) projection'8
  return some t'9

def Gen.iso19111.projstring.projected_from_pipeline {α : Type} [Num α] (steps : (Array Gen.iso19111.projstring.PipeStep)) (hits : Gen.iso19111.projstring.PipelineProj) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.Crs α)) := do
  let step := Rs.idx steps hits.proj
  if hits.anchor ≠ hits.proj then
    let geog_pm := (Gen.iso19111.projstring.step_value (α := α)) (Rs.idx steps hits.anchor) "pm"
    let proj_pm := (Gen.iso19111.projstring.step_value (α := α)) step "pm"
    if ¬ ((Rs.eqIgnoreCase geog_pm proj_pm) = true) then
      throw (Gen.iso19111.model.FactoryError.Invalid "inconsistent pm values between geogCRS and projectedCRS")
  if (step.name = "ob_tran") ∧ (((Gen.iso19111.projstring.is_geographic_name (α := α)) ((Gen.iso19111.projstring.step_value (α := α)) step "o_proj")) = true) then
    let tokens := (Gen.iso19111.projstring.step_tokens (α := α)) step
    let t'1 ← (Gen.iso19111.projstring.proj_based_shell (α := α)) tokens
    let mut crs := t'1
    crs := ({ crs with conversion := ({ crs.conversion with identified := ({ crs.conversion.identified with extension_proj4 := some ((Gen.iso19111.projstring.operation_body (α := α)) tokens) } : (Gen.iso19111.model.Identified α)) } : (Gen.iso19111.model.Conversion α)) } : (Gen.iso19111.model.ProjectedCRS α))
    return Gen.iso19111.model.Crs.Projected crs
  let mut tokens := (Gen.iso19111.projstring.step_tokens (α := α)) step
  let proj_swap := (Gen.iso19111.projstring.projected_index (α := α)) hits.swap hits.swap2 hits.anchor
  let applied_wsu := (decide (step.name = "tmerc")) && ((Option.map (fun (index : Int) => decide (((Gen.iso19111.projstring.step_value (α := α)) (Rs.idx steps index) "order") = "-1,-2")) proj_swap).getD false)
  if applied_wsu = true then
    tokens := tokens.push ("axis", "wsu")
  let mut t'2 : (Gen.iso19111.model.Crs α) := default
  match (Gen.iso19111.projstring.projected_from_proj_string (α := α)) tokens with
  | .ok crs =>
    t'2 := crs
  | .error error =>
    match error with
    | Gen.iso19111.model.FactoryError.Invalid text =>
      if (Rs.startsWith text (Rs.pStr "unsupported +proj=")) = true then
        return (← (Gen.iso19111.projstring.proj_based_projected (α := α)) tokens)
    | _ =>
      pure ()
    throw error
  let mut crs := t'2
  let proj_unit := (Gen.iso19111.projstring.projected_index (α := α)) hits.unit hits.unit2 hits.anchor
  match proj_unit with
  | some index =>
    let t'7 ← Gen.iso19111.projstring.apply_projected_unit (α := α) crs (Rs.idx steps index)
    crs := t'7
  | _ =>
    pure ()
  if ¬ (applied_wsu = true) then
    match proj_swap with
    | some index =>
      let t'11 ← Gen.iso19111.projstring.apply_projected_swap (α := α) crs (Rs.idx steps index)
      crs := t'11
    | _ =>
      pure ()
  return crs

def Gen.iso19111.projstring.pipeline_crs {α : Type} [Num α] (definition : String) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.Crs α)) := do
  let t'1 ← Rs.okOr ((Gen.iso19111.projstring.parse_pipeline (α := α)) definition) (Gen.iso19111.model.FactoryError.Invalid (Gen.iso19111.projstring.UNSUPPORTED_PIPELINE_CRS (α := α) : String))
  let parsed := t'1
  let steps := parsed.steps
  if steps.isEmpty = true then
    throw (Gen.iso19111.model.FactoryError.Invalid (Gen.iso19111.projstring.UNSUPPORTED_PIPELINE_CRS (α := α) : String))
  let geocentric := ((!(Rs.idx steps (0 : Int)).inverted) && (match (Rs.idx steps (0 : Int)).name with | "cart" | "geocent" => true | _ => false)) && (((decide ((Int.ofNat steps.size) = (1 : Int))) && (decide (((Gen.iso19111.projstring.step_value (α := α)) (Rs.idx steps (0 : Int)) "type") = "crs"))) || ((decide ((Int.ofNat steps.size) = (2 : Int))) && (decide ((Rs.idx steps (1 : Int)).name = "unitconvert"))))
  if geocentric = true then
    return (← (Gen.iso19111.projstring.geocentric_from_pipeline (α := α)) steps)
  let mut geog : (Array Int) := #[]
  let mut units : (Array Int) := #[]
  let mut swaps : (Array Int) := #[]
  let mut proj : (Option Int) := none
  let mut unexpected := false
  for (index, step) in steps.mapIdx fun k x => ((k : Int), x) do
    if ((Gen.iso19111.projstring.is_geographic_name (α := α)) step.name) = true then
      geog := geog.push index
    else
      if step.name = "unitconvert" then
        units := units.push index
      else
        if step.name = "axisswap" then
          swaps := swaps.push index
        else
          if proj.isNone = true then
            proj := some index
          else
            unexpected := true
            break
  if (((Int.ofNat geog.size) > (2 : Int)) ∨ ((Int.ofNat units.size) > (2 : Int))) ∨ ((Int.ofNat swaps.size) > (2 : Int)) then
    unexpected := true
  let type_ok := if (Int.ofNat steps.size) = (1 : Int) then (match (Gen.iso19111.projstring.step_value (α := α)) (Rs.idx steps (0 : Int)) "type" with | "" => parsed.global_type_crs | value => decide (value = "crs")) else parsed.global_type_crs
  if ¬ (type_ok = true) then
    unexpected := true
  if unexpected = true then
    throw (Gen.iso19111.model.FactoryError.Invalid (Gen.iso19111.projstring.UNSUPPORTED_PIPELINE_CRS (α := α) : String))
  let i_geog := Rs.getO geog 0
  let i_unit := Rs.getO units 0
  let i_unit2 := Rs.getO units (1 : Int)
  let i_swap := Rs.getO swaps 0
  let i_swap2 := Rs.getO swaps (1 : Int)
  if (((((i_geog = (some (0 : Int))) ∧ ((Int.ofNat geog.size) = (1 : Int))) ∧ (proj.isNone = true)) ∧ ((Int.ofNat units.size) ≤ (1 : Int))) ∧ ((Int.ofNat swaps.size) ≤ (1 : Int))) ∧ (¬ ((Rs.idx steps (0 : Int)).inverted = true)) then
    return (← (Gen.iso19111.projstring.geographic_from_pipeline (α := α)) steps i_unit i_swap)
  match proj.filter (fun (index : Int) => !(Rs.idx steps index).inverted) with
  | some i_proj =>
    if ((Int.ofNat geog.size) < (2 : Int)) ∧ (((Option.map (fun (index : Int) => decide ((index + (1 : Int)) = i_proj)) i_geog).getD true) = true) then
      let anchor := i_geog.getD i_proj
      return (← (Gen.iso19111.projstring.projected_from_pipeline (α := α)) steps ({ proj := i_proj, anchor := anchor, unit := i_unit, unit2 := i_unit2, swap := i_swap, swap2 := i_swap2 } : Gen.iso19111.projstring.PipelineProj))
  | _ =>
    pure ()
  throw (Gen.iso19111.model.FactoryError.Invalid (Gen.iso19111.projstring.UNSUPPORTED_PIPELINE_CRS (α := α) : String))

def Gen.iso19111.projstring.write_proj_extension_end {α : Type} [Num α] (crs : (Gen.iso19111.model.Crs α)) (formatter : Gen.iso19111.pipeline.PipelineFormatter) : (Except Gen.iso19111.model.FactoryError Gen.iso19111.pipeline.PipelineFormatter) := do
  let mut formatter := formatter
  match (Gen.iso19111.projstring.proj_extension (α := α)) crs with
  | some text =>
    let t'2 := Gen.iso19111.pipeline.PipelineFormatter.ingest_proj_string (α := α) formatter text
    formatter := t'2
  | _ =>
    let t'3 ← Gen.iso19111.model.Crs.export_with (α := α) crs ({ (default : (Gen.iso19111.projstring.ProjExtras α)) with legacy_crs_to_crs := true } : (Gen.iso19111.projstring.ProjExtras α))
    let text := t'3
    let geocentric := match (Gen.iso19111.projstring.base_of (α := α)) crs with | Gen.iso19111.model.Crs.Geodetic (Gen.iso19111.model.GeodeticCRS.Geocentric _) => true | _ => false
    let body := Rs.join ((Rs.words text).filter (fun (token : String) => (!(match token with | "+type=crs" | "+no_defs" => true | _ => false)) && (geocentric || (decide (token ≠ "+units=m"))))) " "
    let t'5 := Gen.iso19111.pipeline.PipelineFormatter.ingest_proj_string (α := α) formatter body
    formatter := t'5
    match crs with
    | Gen.iso19111.model.Crs.Projected projected =>
      if ((Gen.iso19111.projstring.has_north_east_axes (α := α)) projected) = true then
        let t'8 := Gen.iso19111.pipeline.PipelineFormatter.add_step (α := α) formatter "axisswap"
        formatter := t'8
        let t'10 := Gen.iso19111.pipeline.PipelineFormatter.add_param (α := α) formatter "order" "2,1"
        formatter := t'10
    | _ =>
      pure ()
  match (Gen.iso19111.projstring.geographic_of (α := α)) ((Gen.iso19111.projstring.base_of (α := α)) crs) with
  | some geographic =>
    let mut angular : Gen.iso19111.pipeline.PipelineFormatter := (default : Gen.iso19111.pipeline.PipelineFormatter)
    let t'13 ← Gen.iso19111.transform_export.angular_unit_and_axis_swap (α := α) (Gen.iso19111.model.EllipsoidalCS.axes' (α := α) (Gen.iso19111.model.GeographicCRS.coordinate_system' (α := α) geographic)) angular
    angular := t'13
    let t'15 := Gen.iso19111.pipeline.PipelineFormatter.ingest_proj_string (α := α) formatter (Gen.iso19111.pipeline.PipelineFormatter.finish (α := α) angular Gen.iso19111.pipeline.ProjLines.Single)
    formatter := t'15
  | _ =>
    pure ()
  return formatter

def Gen.iso19111.projstring.operation_from_proj_extensions {α : Type} [Num α] (source : (Gen.iso19111.model.Crs α)) (target : (Gen.iso19111.model.Crs α)) : (Except Gen.iso19111.model.FactoryError (Option (Gen.iso19111.model.CoordinateOperation α))) := do
  if ¬ (((Gen.iso19111.projstring.has_proj_extension (α := α)) source target) = true) then
    return none
  let mut formatter : Gen.iso19111.pipeline.PipelineFormatter := (default : Gen.iso19111.pipeline.PipelineFormatter)
  let t'2 := Gen.iso19111.pipeline.PipelineFormatter.start_inversion (α := α) formatter
  formatter := t'2
  let t'4 ← Gen.iso19111.projstring.write_proj_extension_end (α := α) source formatter
  formatter := t'4
  let t'6 := Gen.iso19111.pipeline.PipelineFormatter.stop_inversion (α := α) formatter
  formatter := t'6
  let t'8 ← Gen.iso19111.projstring.write_proj_extension_end (α := α) target formatter
  formatter := t'8
  let text := Gen.iso19111.pipeline.PipelineFormatter.finish (α := α) formatter Gen.iso19111.pipeline.ProjLines.Single
  let props := Gen.iso19111.buildop.OpProps.name' (α := α) (Gen.iso19111.buildop.OpProps.new (α := α)) ("Transformation from " ++ (Gen.iso19111.model.Crs.name (α := α) source) ++ " to " ++ (Gen.iso19111.model.Crs.name (α := α) target))
  let t'9 ← (Gen.iso19111.model.Conversion.create_proj_based (α := α)) props text
  let operation := Gen.iso19111.model.Conversion.with_endpoints (α := α) t'9 source target
  return some (Gen.iso19111.model.CoordinateOperation.Conversion operation)

def Gen.iso19111.projstring.pipeline_reads_as_operation {α : Type} [Num α] (definition : String) : Bool := Id.run do
  let tokens := (Gen.iso19111.projstring.keys_read_by_proj (α := α)) definition ((Gen.iso19111.projstring.proj_tokens (α := α)) definition)
  if ¬ ((match (Gen.iso19111.projstring.krovak_from_pipeline (α := α)) tokens with | .ok none => true | _ => false) = true) then
    return false
  return match (Gen.iso19111.projstring.pipeline_crs (α := α)) definition with | .error (Gen.iso19111.model.FactoryError.Invalid text) => (if (text = (Gen.iso19111.projstring.UNSUPPORTED_PIPELINE_CRS (α := α) : String)) then true else (match (Gen.iso19111.projstring.pipeline_crs (α := α)) definition with | _ => false)) | _ => (match (Gen.iso19111.projstring.pipeline_crs (α := α)) definition with | _ => false)

end ProjModel
