-- Written by formal/extract from src/projections/gridshift/mod.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.gridpath.s05
import ProjModel.Gen.projections.gridshift.geotiff.s05
import ProjModel.Gen.projections.gridshift.s00
import ProjModel.Gen.projections.gridshift.s05

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

def Gen.projections.gridshift.node_from_ifd {α : Type} [Num α] (ifd : (Gen.projections.gridshift.geotiff.RawIfd α)) (horizontal : (Option (Gen.projections.gridshift.HorizSpec α))) (vertical : (Option Int)) : (Gen.projections.gridshift.Node α) :=
  (let grid_name := (Gen.projections.gridshift.lookup (α := α)) ifd.meta' (-1 : Int) "grid_name"; let parent_name := (Gen.projections.gridshift.lookup (α := α)) ifd.meta' (-1 : Int) "parent_grid_name"; ({ width := ifd.width, height := ifd.height, extent := ifd.extent, bottom_up := ifd.bottom_up, spp := ifd.spp, samples := ifd.samples, scale := ifd.scale, offset := ifd.offset, nodata := ifd.nodata, meta' := ifd.meta', grid_name := grid_name, parent_name := parent_name, children := #[], inherit := none, horizontal := horizontal, vertical := vertical } : (Gen.projections.gridshift.Node α)))

def Gen.projections.gridshift.GridSet.from_tiff_generic {α : Type} [Num α] (ifds : (Array (Gen.projections.gridshift.geotiff.RawIfd α))) : (Except Gen.projections.gridshift.Fail (Gen.projections.gridshift.GridSet α)) := do
  let mut set := Gen.projections.gridshift.GridSet.fresh (α := α)
  for (index, ifd) in ifds.mapIdx fun k x => ((k : Int), x) do
    let t'1 ← (Gen.projections.gridshift.skipped_page (α := α)) ifd.subfile index
    if t'1 = true then
      continue
    let t'3 := Gen.projections.gridshift.GridSet.insert (α := α) set ((Gen.projections.gridshift.node_from_ifd (α := α)) ifd none none) Gen.projections.gridshift.Attach.Extent
    set := t'3
  if set.roots.isEmpty = true then
    throw Gen.projections.gridshift.Fail.Invalid
  return set

inductive Gen.projections.gridshift.Source (α : Type) where
  | Bytes (f0 : (Array Int))
  | Tiles (f0 : (Array (Gen.projections.gridshift.geotiff.RawIfd α)))
deriving Inhabited

def Gen.projections.gridshift.GridSet.from_tiff_horizontal {α : Type} [Num α] (ifds : (Array (Gen.projections.gridshift.geotiff.RawIfd α))) : (Except Gen.projections.gridshift.Fail (Gen.projections.gridshift.GridSet α)) := do
  let mut set := Gen.projections.gridshift.GridSet.fresh (α := α)
  let mut lat_i := (0 : Int)
  let mut lon_i := (1 : Int)
  let mut factor := (Gen.projections.gridshift.ARCSEC (α := α) : α)
  let mut positive_east := true
  for (index, ifd) in ifds.mapIdx fun k x => ((k : Int), x) do
    let t'1 ← (Gen.projections.gridshift.skipped_page (α := α)) ifd.subfile index
    if t'1 = true then
      continue
    if ifd.spp < (2 : Int) then
      if index = (0 : Int) then
        throw Gen.projections.gridshift.Fail.Invalid
      continue
    let mut saw := false
    let mut saw_lat := false
    let mut saw_lon := false
    for band in Rs.rangeI (0 : Int) ifd.spp do
      let desc := (Gen.projections.gridshift.lookup (α := α)) ifd.meta' ((if (-(2 ^ 31)) ≤ band ∧ band ≤ (2 ^ 31 - 1) then Except.ok band else Except.error ()).toOption.getD (0 : Int)) "DESCRIPTION"
      if ¬ (desc.isEmpty = true) then
        saw := true
      if desc = "latitude_offset" then
        lat_i := band
        saw_lat := true
      else
        if desc = "longitude_offset" then
          lon_i := band
          saw_lon := true
    if ((saw = true) ∧ (¬ (saw_lat = true))) ∧ (¬ (saw_lon = true)) then
      if index = (0 : Int) then
        throw Gen.projections.gridshift.Fail.Invalid
      continue
    if ((saw_lat ≠ saw_lon) ∨ (lat_i ≥ ifd.spp)) ∨ (lon_i ≥ ifd.spp) then
      throw Gen.projections.gridshift.Fail.Invalid
    if saw_lon = true then
      let positive := (Gen.projections.gridshift.lookup (α := α)) ifd.meta' ((if (-(2 ^ 31)) ≤ lon_i ∧ lon_i ≤ (2 ^ 31 - 1) then Except.ok lon_i else Except.error ()).toOption.getD (0 : Int)) "positive_value"
      if ¬ (positive.isEmpty = true) then
        let mut t'2 : Bool := default
        match positive with
        | "east" =>
          t'2 := true
        | "west" =>
          t'2 := false
        | _ =>
          throw Gen.projections.gridshift.Fail.Invalid
        positive_east := t'2
    let unit_lat := (Gen.projections.gridshift.lookup (α := α)) ifd.meta' ((if (-(2 ^ 31)) ≤ lat_i ∧ lat_i ≤ (2 ^ 31 - 1) then Except.ok lat_i else Except.error ()).toOption.getD (0 : Int)) "UNITTYPE"
    let unit_lon := (Gen.projections.gridshift.lookup (α := α)) ifd.meta' ((if (-(2 ^ 31)) ≤ lon_i ∧ lon_i ≤ (2 ^ 31 - 1) then Except.ok lon_i else Except.error ()).toOption.getD (0 : Int)) "UNITTYPE"
    if unit_lat ≠ unit_lon then
      throw Gen.projections.gridshift.Fail.Invalid
    if ¬ (unit_lat.isEmpty = true) then
      let mut t'6 : α := default
      match unit_lat with
      | "arc-second" | "arc-seconds per year" =>
        t'6 := (Gen.projections.gridshift.ARCSEC (α := α) : α)
      | "radian" =>
        t'6 := (1.0 : α)
      | "degree" =>
        t'6 := (Num.pi : α) / (180.0 : α)
      | _ =>
        throw Gen.projections.gridshift.Fail.Invalid
      factor := t'6
    let spec := ({ lat := lat_i, lon := lon_i, to_radian := factor, positive_east := positive_east } : (Gen.projections.gridshift.HorizSpec α))
    let t'12 := Gen.projections.gridshift.GridSet.insert (α := α) set ((Gen.projections.gridshift.node_from_ifd (α := α)) ifd (some spec) none) Gen.projections.gridshift.Attach.Extent
    set := t'12
  if set.roots.isEmpty = true then
    throw Gen.projections.gridshift.Fail.Invalid
  return set

def Gen.projections.gridshift.GridSet.from_tiff_vertical {α : Type} [Num α] (ifds : (Array (Gen.projections.gridshift.geotiff.RawIfd α))) : (Except Gen.projections.gridshift.Fail (Gen.projections.gridshift.GridSet α)) := do
  let mut set := Gen.projections.gridshift.GridSet.fresh (α := α)
  let mut sample := (0 : Int)
  for (index, ifd) in ifds.mapIdx fun k x => ((k : Int), x) do
    let t'1 ← (Gen.projections.gridshift.skipped_page (α := α)) ifd.subfile index
    if t'1 = true then
      continue
    let mut saw := false
    let mut saw_shift := false
    for band in Rs.rangeI (0 : Int) ifd.spp do
      let desc := (Gen.projections.gridshift.lookup (α := α)) ifd.meta' ((if (-(2 ^ 31)) ≤ band ∧ band ≤ (2 ^ 31 - 1) then Except.ok band else Except.error ()).toOption.getD (0 : Int)) "DESCRIPTION"
      if ¬ (desc.isEmpty = true) then
        saw := true
      if (match desc with | "geoid_undulation" | "vertical_offset" | "hydroid_height" | "ellipsoidal_height_offset" => true | _ => false) = true then
        sample := band
        saw_shift := true
    if (saw = true) ∧ (¬ (saw_shift = true)) then
      if index = (0 : Int) then
        throw Gen.projections.gridshift.Fail.Invalid
      continue
    if sample ≥ ifd.spp then
      throw Gen.projections.gridshift.Fail.Invalid
    let t'3 := Gen.projections.gridshift.GridSet.insert (α := α) set ((Gen.projections.gridshift.node_from_ifd (α := α)) ifd none (some sample)) Gen.projections.gridshift.Attach.Extent
    set := t'3
  if set.roots.isEmpty = true then
    throw Gen.projections.gridshift.Fail.Invalid
  return set

def Gen.projections.gridshift.opened_name {α : Type} [Num α] (name : String) : String :=
  (Option.map (fun (path : String) => path) ((Gen.gridpath.resolve (α := α)) name)).getD ((fun (_ : Unit) => name) ())

end ProjModel
