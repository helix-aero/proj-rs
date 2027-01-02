-- Written by formal/extract from src/projections/gridshift/geotiff/mod.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.grid_file.s03
import ProjModel.Gen.outside.s00
import ProjModel.Gen.outside.s04
import ProjModel.Gen.projections.gridshift.geotiff.ifd.s00
import ProjModel.Gen.projections.gridshift.geotiff.ifd.s04
import ProjModel.Gen.projections.gridshift.geotiff.ifd.s06
import ProjModel.Gen.projections.gridshift.geotiff.s00
import ProjModel.Gen.projections.gridshift.geotiff.s05
import ProjModel.Gen.projections.tiff_codec

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.projections.gridshift.geotiff.load_lazy_images {α : Type} [Num α] (file : (Gen.grid_file.GridFile α)) : (Except Unit (Option (Array (Gen.projections.gridshift.geotiff.RawIfd α)))) := do
  let t'1 ← (Gen.outside.whole_file (α := α)) file
  let bytes := t'1
  let order := if (#[(77 : Int), (77 : Int)].toList.isPrefixOf bytes.toList) = true then Gen.projections.tiff_codec.ByteOrder.Big else Gen.projections.tiff_codec.ByteOrder.Little
  let t'2 ← (Gen.outside.Decoder.of (α := α)) bytes
  let mut decoder := t'2
  let mut out : (Array (Gen.projections.gridshift.geotiff.RawIfd α)) := #[]
  for _ in [0:Rs.loopFuel] do
    let mode := Gen.projections.gridshift.geotiff.ifd.Mode.Lazy file order (Int.ofNat out.size)
    let t'5 := Gen.projections.gridshift.geotiff.ifd.read_ifd (α := α) decoder mode
    match t'5 with
    | .ok (t'3, t'4) =>
      decoder := t'4
    | .error _ => pure ()
    match Except.map (fun x => x.1) t'5 with
    | .ok ifd =>
      out := out.push ifd
    | .error Gen.projections.gridshift.geotiff.ifd.IfdFail.NotLazy =>
      return none
    | .error Gen.projections.gridshift.geotiff.ifd.IfdFail.Invalid =>
      if out.isEmpty = true then
        throw ()
      break
    if ¬ ((Gen.outside.Decoder.more_images (α := α) decoder) = true) then
      break
    let t'8 := Gen.outside.Decoder.next_image (α := α) decoder
    match t'8 with
    | .ok t'7 =>
      decoder := t'7
    | .error _ => pure ()
    if (Except.map (fun _ => ()) t'8).toOption.isNone = true then
      break
  return some out

@[nospecialize] def Gen.projections.gridshift.geotiff.load_lazy {α : Type} [Num α] (file : (Gen.grid_file.GridFile α)) : (Except Unit (Option (Array (Gen.projections.gridshift.geotiff.RawIfd α)))) :=
  ((Gen.projections.gridshift.geotiff.contained (α := α)) (fun (_ : Unit) => (Gen.projections.gridshift.geotiff.load_lazy_images (α := α)) file) : (Except Unit (Option (Array (Gen.projections.gridshift.geotiff.RawIfd α)))))

@[nospecialize] def Gen.projections.gridshift.geotiff.load_images {α : Type} [Num α] (bytes : (Array Int)) : (Except Unit (Array (Gen.projections.gridshift.geotiff.RawIfd α))) := do
  let order := if (#[(77 : Int), (77 : Int)].toList.isPrefixOf bytes.toList) = true then Gen.projections.tiff_codec.ByteOrder.Big else Gen.projections.tiff_codec.ByteOrder.Little
  let t'1 ← (Gen.outside.Decoder.of (α := α)) bytes
  let mut decoder := t'1
  let mut out : (Array (Gen.projections.gridshift.geotiff.RawIfd α)) := #[]
  for _ in [0:Rs.loopFuel] do
    let t'4 := Gen.projections.gridshift.geotiff.ifd.read_ifd (α := α) decoder (Gen.projections.gridshift.geotiff.ifd.Mode.Eager order)
    match t'4 with
    | .ok (t'2, t'3) =>
      decoder := t'3
    | .error _ => pure ()
    match Except.map (fun x => x.1) t'4 with
    | .ok ifd =>
      out := out.push ifd
    | .error _ =>
      break
    if ¬ ((Gen.outside.Decoder.more_images (α := α) decoder) = true) then
      break
    let t'7 := Gen.outside.Decoder.next_image (α := α) decoder
    match t'7 with
    | .ok t'6 =>
      decoder := t'6
    | .error _ => pure ()
    if (Except.map (fun _ => ()) t'7).toOption.isNone = true then
      break
  if out.isEmpty = true then
    throw ()
  else
    return out

@[nospecialize] def Gen.projections.gridshift.geotiff.load {α : Type} [Num α] (bytes : (Array Int)) : (Except Unit (Array (Gen.projections.gridshift.geotiff.RawIfd α))) :=
  ((Gen.projections.gridshift.geotiff.contained (α := α)) (fun (_ : Unit) => (Gen.projections.gridshift.geotiff.load_images (α := α)) bytes) : (Except Unit (Array (Gen.projections.gridshift.geotiff.RawIfd α))))

@[nospecialize] def Gen.projections.gridshift.geotiff.load_lazy_images_written {α : Type} [Num α] (file : (Gen.grid_file.GridFile α)) : (Except Unit (Option (Array (Gen.projections.gridshift.geotiff.RawIfd α)))) := do
  let mut opened : (Gen.grid_file.GridFile α) := (.ok file : Except Unit _).toOption.getD default
  let t'3 := Gen.grid_file.GridFile.read_at (α := α) opened (0 : Int) (2 : Int)
  match t'3 with
  | .ok (t'1, t'2) =>
    opened := t'2
  | .error _ => pure ()
  let t'4 ← Except.mapError (fun (_ : Gen.outside.IoError) => ()) (Except.map (fun x => x.1) t'3)
  let head := t'4
  let order := if head = #[(77 : Int), (77 : Int)] then Gen.projections.tiff_codec.ByteOrder.Big else Gen.projections.tiff_codec.ByteOrder.Little
  let t'5 ← (Gen.outside.whole_file (α := α)) file
  let bytes := t'5
  let t'6 ← (Gen.outside.Decoder.of (α := α)) bytes
  let mut decoder := t'6
  let mut out : (Array (Gen.projections.gridshift.geotiff.RawIfd α)) := #[]
  for _ in [0:Rs.loopFuel] do
    let mode := Gen.projections.gridshift.geotiff.ifd.Mode.Lazy file order (Int.ofNat out.size)
    let t'9 := Gen.projections.gridshift.geotiff.ifd.read_ifd (α := α) decoder mode
    match t'9 with
    | .ok (t'7, t'8) =>
      decoder := t'8
    | .error _ => pure ()
    match Except.map (fun x => x.1) t'9 with
    | .ok ifd =>
      out := out.push ifd
    | .error Gen.projections.gridshift.geotiff.ifd.IfdFail.NotLazy =>
      return none
    | .error Gen.projections.gridshift.geotiff.ifd.IfdFail.Invalid =>
      if out.isEmpty = true then
        throw ()
      break
    if ¬ ((Gen.outside.Decoder.more_images (α := α) decoder) = true) then
      break
    let t'12 := Gen.outside.Decoder.next_image (α := α) decoder
    match t'12 with
    | .ok t'11 =>
      decoder := t'11
    | .error _ => pure ()
    if (Except.map (fun _ => ()) t'12).toOption.isNone = true then
      break
  return some out

end ProjModel
