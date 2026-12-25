-- Written by formal/extract from src/projections/gridshift/geotiff/samples.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.outside.s00
import ProjModel.Gen.outside.s02
import ProjModel.Gen.projections.gridshift.geotiff.samples.s01
import ProjModel.Gen.projections.gridshift.tiles.s00

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.projections.gridshift.geotiff.samples.decode_samples {α : Type} [Num α] (decoder : Gen.outside.Decoder) (width : Int) (height : Int) (spp : Int) (storage : Gen.projections.gridshift.tiles.Storage) : (Except Unit ((Array α) × Gen.outside.Decoder)) := do
  let mut decoder := decoder
  let (tile_w, tile_h) := Gen.outside.Decoder.chunk_dimensions (α := α) decoder
  if (tile_w = (0 : Int)) ∨ (tile_h = (0 : Int)) then
    throw ()
  let across := Int.tdiv (width + tile_w - 1) tile_w
  let down := Int.tdiv (height + tile_h - 1) tile_h
  let t'1 ← Rs.okOr (Rs.checkedI 0 (2 ^ 32 - 1) (across * down)) ()
  let per_plane := t'1
  let mut t'2 : Int := default
  if (match storage with | Gen.projections.gridshift.tiles.Storage.Separate => true | _ => false) = true then
    let t'3 ← Except.mapError (fun (_ : Unit) => ()) (if 0 ≤ spp ∧ spp ≤ (2 ^ 32 - 1) then Except.ok spp else Except.error ())
    t'2 := t'3
  else
    t'2 := (1 : Int)
  let planes := t'2
  let t'4 ← Rs.okOr (Rs.checkedI 0 (2 ^ 32 - 1) (per_plane * planes)) ()
  let total := t'4
  let t'5 ← Except.mapError (fun (_ : Unit) => ()) (if 0 ≤ width ∧ width ≤ (2 ^ 64 - 1) then Except.ok width else Except.error ())
  let width_us := t'5
  let t'6 ← Except.mapError (fun (_ : Unit) => ()) (if 0 ≤ height ∧ height ≤ (2 ^ 64 - 1) then Except.ok height else Except.error ())
  let height_us := t'6
  let t'7 ← Rs.okOr ((Rs.checkedI 0 (2 ^ 64 - 1) (width_us * height_us)).bind (fun (pixels : Int) => Rs.checkedI 0 (2 ^ 64 - 1) (pixels * spp))) ()
  let len := t'7
  if len > (((64 : Int) * (1024 : Int)) * (1024 : Int)) then
    throw ()
  let mut dest := Array.replicate (Int.toNat len) (0.0 : α)
  for index in Rs.rangeI (0 : Int) total do
    let t'8 ← Except.mapError (fun (_ : Unit) => ()) (Gen.outside.Decoder.read_chunk (α := α) decoder index)
    let chunk := t'8
    let t'9 ← (Gen.projections.gridshift.geotiff.samples.to_f32 (α := α)) chunk
    let values := t'9
    let (data_w, data_h) := Gen.outside.Decoder.chunk_data_dimensions (α := α) decoder index
    let local' := Int.tmod index per_plane
    let t'10 ← Except.mapError (fun (_ : Unit) => ()) (if 0 ≤ (Int.tdiv index per_plane) ∧ (Int.tdiv index per_plane) ≤ (2 ^ 64 - 1) then Except.ok (Int.tdiv index per_plane) else Except.error ())
    let plane := t'10
    let col := Int.tmod local' across
    let row := Int.tdiv local' across
    let t'11 ← Except.mapError (fun (_ : Unit) => ()) (if 0 ≤ (Rs.imax 0 (Rs.imin (2 ^ 32 - 1) (col * tile_w))) ∧ (Rs.imax 0 (Rs.imin (2 ^ 32 - 1) (col * tile_w))) ≤ (2 ^ 64 - 1) then Except.ok (Rs.imax 0 (Rs.imin (2 ^ 32 - 1) (col * tile_w))) else Except.error ())
    let x0 := t'11
    let t'12 ← Except.mapError (fun (_ : Unit) => ()) (if 0 ≤ (Rs.imax 0 (Rs.imin (2 ^ 32 - 1) (row * tile_h))) ∧ (Rs.imax 0 (Rs.imin (2 ^ 32 - 1) (row * tile_h))) ≤ (2 ^ 64 - 1) then Except.ok (Rs.imax 0 (Rs.imin (2 ^ 32 - 1) (row * tile_h))) else Except.error ())
    let y0 := t'12
    let valid_w := Rs.imin (Rs.imax 0 (Rs.imin (2 ^ 64 - 1) (width_us - x0))) ((if 0 ≤ tile_w ∧ tile_w ≤ (2 ^ 64 - 1) then Except.ok tile_w else Except.error ()).toOption.getD (0 : Int))
    let valid_h := Rs.imin (Rs.imax 0 (Rs.imin (2 ^ 64 - 1) (height_us - y0))) ((if 0 ≤ tile_h ∧ tile_h ≤ (2 ^ 64 - 1) then Except.ok tile_h else Except.error ()).toOption.getD (0 : Int))
    let t'13 ← Except.mapError (fun (_ : Unit) => ()) (if 0 ≤ data_w ∧ data_w ≤ (2 ^ 64 - 1) then Except.ok data_w else Except.error ())
    let data_w_us := t'13
    let t'14 ← Except.mapError (fun (_ : Unit) => ()) (if 0 ≤ data_h ∧ data_h ≤ (2 ^ 64 - 1) then Except.ok data_h else Except.error ())
    let data_h_us := t'14
    let copy_w := Rs.imin valid_w data_w_us
    let copy_h := Rs.imin valid_h data_h_us
    let t'16 ← Gen.projections.gridshift.geotiff.samples.place (α := α) dest width_us spp storage plane x0 y0 data_w_us copy_w copy_h values
    dest := t'16
  return (dest, decoder)

end ProjModel
