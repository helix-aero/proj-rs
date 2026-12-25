-- Written by formal/extract from src/projections/gridshift/mod.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.ellipsoid
import ProjModel.Gen.engine.s00
import ProjModel.Gen.engine.s01
import ProjModel.Gen.grid_file.s02
import ProjModel.Gen.grid_file.s03
import ProjModel.Gen.gridpath.s05
import ProjModel.Gen.gridpath.s09
import ProjModel.Gen.network.s00
import ProjModel.Gen.network_chunks.s00
import ProjModel.Gen.network_chunks.s02
import ProjModel.Gen.network_chunks.s07
import ProjModel.Gen.projections.gridshift.geotiff.s00
import ProjModel.Gen.projections.gridshift.geotiff.s07
import ProjModel.Gen.projections.gridshift.ntv1.s00
import ProjModel.Gen.projections.gridshift.ntv1.s02
import ProjModel.Gen.projections.gridshift.ntv2.s00
import ProjModel.Gen.projections.gridshift.ntv2.s01
import ProjModel.Gen.projections.gridshift.s00
import ProjModel.Gen.projections.gridshift.s01
import ProjModel.Gen.projections.gridshift.s04
import ProjModel.Gen.projections.gridshift.s05
import ProjModel.Gen.projections.gridshift.s06
import ProjModel.Gen.projections.gridshift.s07

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.projections.gridshift.read_local {α : Type} [Num α] (name : String) : (Except Gen.projections.gridshift.Fail (Gen.projections.gridshift.Source α)) := do
  let opened := ((Gen.gridpath.resolve (α := α)) name).bind (fun (path : String) => ((Gen.grid_file.LocalFile.open' (α := α)) path).toOption)
  match opened with
  | some local' =>
    let file := Gen.grid_file.GridFile.Local local'
    let images := (Gen.projections.gridshift.geotiff.load_lazy (α := α)) file
    let t'3 := Gen.grid_file.GridFile.release (α := α) ((Gen.projections.gridshift.lock_file (α := α)) file)
    match images with
    | .ok (some ifds) =>
      return Gen.projections.gridshift.Source.Tiles ifds
    | _ =>
      pure ()
  | _ =>
    pure ()
  Rs.okOr (Option.map Gen.projections.gridshift.Source.Bytes ((Gen.gridpath.read (α := α)) name)) Gen.projections.gridshift.Fail.Missing

@[nospecialize] def Gen.projections.gridshift.read_grid {α : Type} [Num α] (name : String) : (Except Gen.projections.gridshift.Fail (Gen.projections.gridshift.Source α)) := do
  let some remote := (Gen.network_chunks.callback_file (α := α)) name
    | return (← (Gen.projections.gridshift.read_local (α := α)) name)
  let mut remote := remote
  let mut t'1 : (Array Int) := default
  let t'4 := Gen.network_chunks.RemoteFile.read_at (α := α) remote (0 : Int) (Gen.network_chunks.CHUNK_SIZE (α := α) : Int)
  match t'4 with
  | .ok (t'2, t'3) =>
    remote := t'3
  | .error _ => pure ()
  match Except.map (fun x => x.1) t'4 with
  | .ok head =>
    t'1 := head
  | .error error =>
    throw Gen.projections.gridshift.Fail.Missing
  let head := t'1
  let file := Gen.grid_file.GridFile.Remote remote
  if ((Gen.projections.gridshift.geotiff.is_tiff (α := α)) head) = true then
    match (Gen.projections.gridshift.geotiff.load_lazy (α := α)) file with
    | .ok (some ifds) =>
      return Gen.projections.gridshift.Source.Tiles ifds
    | _ =>
      pure ()
  else
    if ¬ ((((((Gen.projections.gridshift.ntv2.is_ntv2 (α := α)) head) = true) ∨ (((Gen.projections.gridshift.ntv1.is_ntv1 (α := α)) head) = true)) ∨ (((Gen.projections.gridshift.is_ctable2 (α := α)) head) = true)) ∨ (((Gen.projections.gridshift.gtx_name (α := α)) name) = true)) then
      throw Gen.projections.gridshift.Fail.Invalid
  let (t'5, t'6) := Gen.grid_file.GridFile.read_whole (α := α) ((Gen.projections.gridshift.lock_file (α := α)) file) (Gen.network.MAX_GRID_BYTES (α := α) : Int)
  let t'7 ← Rs.okOr t'5 Gen.projections.gridshift.Fail.Missing
  let bytes := t'7
  return Gen.projections.gridshift.Source.Bytes bytes

@[nospecialize] def Gen.projections.gridshift.open_generic {α : Type} [Num α] (name : String) : (Except Gen.projections.gridshift.Fail (Gen.projections.gridshift.GridSet α)) := do
  if name = "null" then
    return Gen.projections.gridshift.GridSet.null_grid (α := α)
  let mut t'1 : (Array Int) := default
  let t'2 ← (Gen.projections.gridshift.read_grid (α := α)) name
  match t'2 with
  | Gen.projections.gridshift.Source.Tiles ifds =>
    return (← (Gen.projections.gridshift.GridSet.from_tiff_generic (α := α)) ifds)
  | Gen.projections.gridshift.Source.Bytes bytes =>
    t'1 := bytes
  let bytes := t'1
  if ((Gen.projections.gridshift.geotiff.is_tiff (α := α)) bytes) = true then
    let t'3 ← Except.mapError (fun (() : Unit) => Gen.projections.gridshift.Fail.Invalid) ((Gen.projections.gridshift.geotiff.load (α := α)) bytes)
    let ifds := t'3
    return (← (Gen.projections.gridshift.GridSet.from_tiff_generic (α := α)) ifds)
  throw Gen.projections.gridshift.Fail.Invalid

@[nospecialize] def Gen.projections.gridshift.generic {α : Type} [Num α] (params : Gen.engine.Params) (frame : (Gen.engine.Frame α)) (grids : String) : (Except Gen.engine.CreateError (Gen.projections.gridshift.Generic α)) := do
  let t'1 ← (Gen.projections.gridshift.load_all (α := α)) grids (Gen.projections.gridshift.open_generic (α := α))
  let sets := t'1
  let mut t'2 : Gen.projections.gridshift.Interp := default
  match Gen.engine.Params.text (α := α) params "interpolation" with
  | none =>
    t'2 := Gen.projections.gridshift.Interp.FromGrid
  | some "bilinear" =>
    t'2 := Gen.projections.gridshift.Interp.Bilinear
  | some "biquadratic" =>
    t'2 := Gen.projections.gridshift.Interp.Biquadratic
  | some _ =>
    throw ((Gen.engine.CreateError.illegal (α := α)) "Unsupported value for +interpolation.")
  let interpolation := t'2
  let t'3 ← (Gen.projections.gridshift.classify (α := α)) sets
  let mut model := t'3
  model := ({ model with interpolation := interpolation } : (Gen.projections.gridshift.Model α))
  if (Gen.engine.Params.flag (α := α) params "no_z_transform") = true then
    model := ({ model with height := Gen.projections.gridshift.Height.Skip } : (Gen.projections.gridshift.Model α))
  match Gen.engine.Params.text (α := α) params "coord_type" with
  | some kind =>
    match kind with
    | "projected" =>
      if (model.space ≠ Gen.projections.gridshift.Domain.Projected) ∧ (¬ (sets.isEmpty = true)) then
        throw (Gen.engine.CreateError.IllegalValue "coord_type")
      model := ({ model with space := Gen.projections.gridshift.Domain.Projected } : (Gen.projections.gridshift.Model α))
    | "geographic" =>
      if model.space = Gen.projections.gridshift.Domain.Projected then
        throw (Gen.engine.CreateError.IllegalValue "coord_type")
    | _ =>
      throw (Gen.engine.CreateError.IllegalValue "coord_type")
  | _ =>
    pure ()
  return ({ sets := (Gen.projections.gridshift.GridSets.new (α := α)) grids (Gen.projections.gridshift.open_generic (α := α)) sets, model := model, a := Gen.ellipsoid.Ellipsoid.a' (α := α) frame.earth, es := Gen.ellipsoid.Ellipsoid.es' (α := α) frame.earth } : (Gen.projections.gridshift.Generic α))

@[nospecialize] def Gen.projections.gridshift.open_horizontal {α : Type} [Num α] (name : String) : (Except Gen.projections.gridshift.Fail (Gen.projections.gridshift.GridSet α)) := do
  if name = "null" then
    return Gen.projections.gridshift.GridSet.null_grid (α := α)
  let mut t'1 : (Array Int) := default
  let t'2 ← (Gen.projections.gridshift.read_grid (α := α)) name
  match t'2 with
  | Gen.projections.gridshift.Source.Tiles ifds =>
    return (← (Gen.projections.gridshift.GridSet.from_tiff_horizontal (α := α)) ifds)
  | Gen.projections.gridshift.Source.Bytes bytes =>
    t'1 := bytes
  let bytes := t'1
  if ((Gen.projections.gridshift.ntv2.is_ntv2 (α := α)) bytes) = true then
    let t'3 ← Except.mapError (fun (() : Unit) => Gen.projections.gridshift.Fail.Invalid) ((Gen.projections.gridshift.ntv2.load (α := α)) bytes)
    let grids := t'3
    return (Gen.projections.gridshift.GridSet.from_ntv2 (α := α)) grids
  if ((Gen.projections.gridshift.ntv1.is_ntv1 (α := α)) bytes) = true then
    let t'4 ← Except.mapError (fun (() : Unit) => Gen.projections.gridshift.Fail.Invalid) ((Gen.projections.gridshift.ntv1.load (α := α)) bytes)
    let grid := t'4
    return (Gen.projections.gridshift.GridSet.from_ntv2 (α := α)) #[grid]
  if ((Gen.projections.gridshift.geotiff.is_tiff (α := α)) bytes) = true then
    let t'5 ← Except.mapError (fun (() : Unit) => Gen.projections.gridshift.Fail.Invalid) ((Gen.projections.gridshift.geotiff.load (α := α)) bytes)
    let ifds := t'5
    return (← (Gen.projections.gridshift.GridSet.from_tiff_horizontal (α := α)) ifds)
  if ((Gen.projections.gridshift.is_ctable2 (α := α)) bytes) = true then
    return (← (Gen.projections.gridshift.GridSet.from_ctable2 (α := α)) bytes)
  throw Gen.projections.gridshift.Fail.Invalid

@[nospecialize] def Gen.projections.gridshift.horizontal {α : Type} [Num α] (params : Gen.engine.Params) (frame : (Gen.engine.Frame α)) (grids : String) : (Except Gen.engine.CreateError (Gen.projections.gridshift.Horizontal α)) := do
  let t'1 ← (Gen.projections.gridshift.load_all (α := α)) grids (Gen.projections.gridshift.open_horizontal (α := α))
  let sets := t'1
  let t'2 ← Gen.engine.Params.number (α := α) params "t_epoch"
  let t'3 ← (Gen.projections.gridshift.parse_t_final (α := α)) params
  return ({ sets := (Gen.projections.gridshift.GridSets.new (α := α)) grids (Gen.projections.gridshift.open_horizontal (α := α)) sets, t_epoch := t'2.getD (0.0 : α), t_final := t'3, a := Gen.ellipsoid.Ellipsoid.a' (α := α) frame.earth, es := Gen.ellipsoid.Ellipsoid.es' (α := α) frame.earth, prepare := frame.prepare } : (Gen.projections.gridshift.Horizontal α))

@[nospecialize] def Gen.projections.gridshift.open_vertical {α : Type} [Num α] (name : String) : (Except Gen.projections.gridshift.Fail (Gen.projections.gridshift.GridSet α)) := do
  if name = "null" then
    return Gen.projections.gridshift.GridSet.null_grid (α := α)
  let mut t'1 : (Array Int) := default
  let t'2 ← (Gen.projections.gridshift.read_grid (α := α)) name
  match t'2 with
  | Gen.projections.gridshift.Source.Tiles ifds =>
    return (← (Gen.projections.gridshift.GridSet.from_tiff_vertical (α := α)) ifds)
  | Gen.projections.gridshift.Source.Bytes bytes =>
    t'1 := bytes
  let bytes := t'1
  if ((Gen.projections.gridshift.geotiff.is_tiff (α := α)) bytes) = true then
    let t'3 ← Except.mapError (fun (() : Unit) => Gen.projections.gridshift.Fail.Invalid) ((Gen.projections.gridshift.geotiff.load (α := α)) bytes)
    let ifds := t'3
    return (← (Gen.projections.gridshift.GridSet.from_tiff_vertical (α := α)) ifds)
  if ((Gen.projections.gridshift.gtx_name (α := α)) ((Gen.projections.gridshift.opened_name (α := α)) name)) = true then
    return (← (Gen.projections.gridshift.GridSet.from_gtx (α := α)) bytes)
  throw Gen.projections.gridshift.Fail.Invalid

@[nospecialize] def Gen.projections.gridshift.vertical {α : Type} [Num α] (params : Gen.engine.Params) (frame : (Gen.engine.Frame α)) (grids : String) : (Except Gen.engine.CreateError (Gen.projections.gridshift.Vertical α)) := do
  let t'1 ← (Gen.projections.gridshift.load_all (α := α)) grids (Gen.projections.gridshift.open_vertical (α := α))
  let sets := t'1
  let t'2 ← Gen.engine.Params.number (α := α) params "multiplier"
  let t'3 ← Gen.engine.Params.number (α := α) params "t_epoch"
  let t'4 ← (Gen.projections.gridshift.parse_t_final (α := α)) params
  return ({ sets := (Gen.projections.gridshift.GridSets.new (α := α)) grids (Gen.projections.gridshift.open_vertical (α := α)) sets, multiplier := t'2.getD (-1.0 : α), t_epoch := t'3.getD (0.0 : α), t_final := t'4, a := Gen.ellipsoid.Ellipsoid.a' (α := α) frame.earth, es := Gen.ellipsoid.Ellipsoid.es' (α := α) frame.earth, prepare := frame.prepare } : (Gen.projections.gridshift.Vertical α))

@[nospecialize] def Gen.projections.gridshift.xyz_shift {α : Type} [Num α] (params : Gen.engine.Params) (frame : (Gen.engine.Frame α)) (grids : String) : (Except Gen.engine.CreateError (Gen.projections.gridshift.XyzShift α)) := do
  let t'1 ← (Gen.projections.gridshift.load_all (α := α)) grids (Gen.projections.gridshift.open_generic (α := α))
  let sets := t'1
  if sets.isEmpty = true then
    throw (Gen.projections.gridshift.grid_not_found (α := α))
  let mut t'2 : Bool := default
  match Gen.engine.Params.text (α := α) params "grid_ref" with
  | none =>
    t'2 := true
  | some "input_crs" =>
    t'2 := true
  | some "output_crs" =>
    t'2 := false
  | some _ =>
    throw (Gen.engine.CreateError.IllegalValue "grid_ref")
  let grid_ref_is_input := t'2
  let t'3 ← Gen.engine.Params.number (α := α) params "multiplier"
  let multiplier := t'3.getD (1.0 : α)
  if ¬ ((Num.isFinite multiplier) = true) then
    throw (Gen.engine.CreateError.IllegalValue "multiplier")
  for set in sets do
    if set.null = true then
      continue
    for node in set.nodes do
      if node.spp < (3 : Int) then
        throw (Gen.engine.CreateError.IllegalValue "grids")
      let (x_band, y_band, z_band) := (Gen.projections.gridshift.translation_bands (α := α)) node
      for band in #[x_band, y_band, z_band] do
        let unit := Gen.projections.gridshift.Node.own_meta (α := α) node ((Gen.projections.gridshift.i32_band (α := α)) band) "UNITTYPE"
        if (¬ (unit.isEmpty = true)) ∧ (unit ≠ "metre") then
          throw (Gen.engine.CreateError.IllegalValue "grids")
  return ({ sets := (Gen.projections.gridshift.GridSets.new (α := α)) grids (Gen.projections.gridshift.open_generic (α := α)) sets, grid_ref_is_input := grid_ref_is_input, multiplier := multiplier, earth := frame.earth, a := Gen.ellipsoid.Ellipsoid.a' (α := α) frame.earth, es := Gen.ellipsoid.Ellipsoid.es' (α := α) frame.earth } : (Gen.projections.gridshift.XyzShift α))

@[nospecialize] def Gen.projections.gridshift.build {α : Type} [Num α] (name : String) (params : Gen.engine.Params) (frame : (Gen.engine.Frame α)) : (Except Gen.engine.CreateError (Option (Gen.engine.Step α))) :=
  match name with | "hgridshift" => (Gen.projections.gridshift.deferred (α := α)) params frame (fun x0 x1 x2 => ((Gen.projections.gridshift.horizontal (α := α)) x0 x1 x2).map fun r => Gen.projections.gridshift.Horizontal.toStep (α := α) r) | "vgridshift" => (Gen.projections.gridshift.deferred (α := α)) params frame (fun x0 x1 x2 => ((Gen.projections.gridshift.vertical (α := α)) x0 x1 x2).map fun r => Gen.projections.gridshift.Vertical.toStep (α := α) r) | "gridshift" => (Gen.projections.gridshift.deferred (α := α)) params frame (fun x0 x1 x2 => ((Gen.projections.gridshift.generic (α := α)) x0 x1 x2).map fun r => Gen.projections.gridshift.Generic.toStep (α := α) r) | "xyzgridshift" => (Gen.projections.gridshift.deferred (α := α)) params frame (fun x0 x1 x2 => ((Gen.projections.gridshift.xyz_shift (α := α)) x0 x1 x2).map fun r => Gen.projections.gridshift.XyzShift.toStep (α := α) r) | _ => .ok none

end ProjModel
