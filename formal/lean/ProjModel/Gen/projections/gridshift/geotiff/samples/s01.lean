-- Written by formal/extract from src/projections/gridshift/geotiff/samples.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.outside.s00
import ProjModel.Gen.projections.gridshift.geotiff.samples.s00
import ProjModel.Gen.projections.gridshift.tiles.s00
import ProjModel.Gen.projections.tiff_codec

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.projections.gridshift.geotiff.samples.raw_samples {α : Type} [Num α] (bytes : (Array Int)) (format : Int) (bits : Int) (order : Gen.projections.tiff_codec.ByteOrder) : (Except Unit (Array α)) := do
  let size := Int.tdiv bits (8 : Int)
  if (size = (0 : Int)) ∨ ((Int.tmod (Int.ofNat bytes.size) size) ≠ (0 : Int)) then
    throw ()
  let big := decide (order = Gen.projections.tiff_codec.ByteOrder.Big)
  let mut out : (Array α) := #[]
  for k in Rs.rangeI (0 : Int) (Int.tdiv (Int.ofNat bytes.size) size) do
    let word := (Gen.outside.number_at (α := α)) bytes big (Rs.wrapI 64 (k * size)) (Rs.wrapI 64 size)
    let mut t'1 : α := default
    match (format, bits) with
    | (1, 16) =>
      t'1 := Num.toF32 (Num.ofInt word : α)
    | (2, 16) =>
      t'1 := Num.toF32 (Num.ofInt (Rs.wrapI 16 word) : α)
    | (1, 32) =>
      t'1 := Num.toF32 (Num.ofInt word : α)
    | (2, 32) =>
      t'1 := Num.toF32 (Num.ofInt (Rs.wrapI 32 word) : α)
    | (3, 32) =>
      t'1 := (Num.ofBits32 (Rs.wrapU 32 word) : α)
    | (3, 64) =>
      t'1 := Num.toF32 (Num.ofBits (Rs.wrapU 64 word) : α)
    | _ =>
      throw ()
    let value := t'1
    out := out.push value
  return out

@[nospecialize] def Gen.projections.gridshift.geotiff.samples.to_f32 {α : Type} [Num α] (decoded : (Gen.outside.DecodingResult α)) : (Except Unit (Array α)) :=
  match decoded with | Gen.outside.DecodingResult.F32 values => .ok values

@[nospecialize] def Gen.projections.gridshift.geotiff.samples.place {α : Type} [Num α] (dest : (Array α)) (width : Int) (spp : Int) (storage : Gen.projections.gridshift.tiles.Storage) (plane : Int) (x0 : Int) (y0 : Int) (data_w : Int) (copy_w : Int) (copy_h : Int) (chunk : (Array α)) : (Except Unit (Array α)) := do
  let mut dest := dest
  let separate := match storage with | Gen.projections.gridshift.tiles.Storage.Separate => true | _ => false
  let chunk_spp := if separate = true then (1 : Int) else spp
  if (separate = true) ∧ (plane ≥ spp) then
    throw ()
  for row in Rs.rangeI (0 : Int) copy_h do
    for col in Rs.rangeI (0 : Int) copy_w do
      for s in Rs.rangeI (0 : Int) chunk_spp do
        let src := (((row * data_w) + col) * chunk_spp) + s
        let dst := (((((y0 + row) * width) + x0) + col) * spp) + (if separate = true then plane else s)
        if (src ≥ (Int.ofNat chunk.size)) ∨ (dst ≥ (Int.ofNat dest.size)) then
          throw ()
        dest := Rs.setIdx dest dst (Rs.idx chunk src)
  return dest

@[nospecialize] def Gen.projections.gridshift.geotiff.samples.place_written {α : Type} [Num α] (dest : (Array α)) (width : Int) (spp : Int) (storage : Gen.projections.gridshift.tiles.Storage) (plane : Int) (x0 : Int) (y0 : Int) (data_w : Int) (copy_w : Int) (copy_h : Int) (chunk : (Array α)) : (Except Unit (Array α)) := do
  let mut dest := dest
  let separate := match storage with | Gen.projections.gridshift.tiles.Storage.Separate => true | _ => false
  let chunk_spp := if separate = true then (1 : Int) else spp
  if (separate = true) ∧ (plane ≥ spp) then
    throw ()
  if (copy_w = (0 : Int)) ∨ (spp = (0 : Int)) then
    return dest
  for row in Rs.rangeI (0 : Int) copy_h do
    let t'1 ← Rs.okOr (Rs.checkedI 0 (2 ^ 64 - 1) ((row * data_w) * chunk_spp)) ()
    let src := t'1
    let t'2 ← Rs.okOr (Rs.checkedI 0 (2 ^ 64 - 1) ((((y0 + row) * width) + x0) * spp)) ()
    let dst := t'2
    if separate = true then
      let t'3 ← Rs.okOr ((Rs.checkedI 0 (2 ^ 64 - 1) (src + copy_w)).bind (fun (end' : Int) => if src ≤ end' ∧ end' ≤ Int.ofNat chunk.size then some (Rs.slice chunk src end') else none)) ()
      let from' := t'3
      let t'4 ← Rs.okOr (Rs.checkedI 0 (2 ^ 64 - 1) (dst + plane)) ()
      let first := t'4
      let t'5 ← Rs.okOr ((Rs.checkedI 0 (2 ^ 64 - 1) ((copy_w - (1 : Int)) * spp)).bind (fun (offset : Int) => Rs.checkedI 0 (2 ^ 64 - 1) (first + offset))) ()
      let last := t'5
      if last ≥ (Int.ofNat dest.size) then
        throw ()
      for column in Rs.rangeI (0 : Int) copy_w do
        dest := Rs.setIdx dest (first + (column * spp)) (Rs.idx from' column)
    else
      let t'6 ← Rs.okOr (Rs.checkedI 0 (2 ^ 64 - 1) (copy_w * spp)) ()
      let len := t'6
      let t'7 ← Rs.okOr ((Rs.checkedI 0 (2 ^ 64 - 1) (src + len)).bind (fun (end' : Int) => if src ≤ end' ∧ end' ≤ Int.ofNat chunk.size then some (Rs.slice chunk src end') else none)) ()
      let from' := t'7
      let t'8 ← Rs.okOr (Rs.checkedI 0 (2 ^ 64 - 1) (dst + len)) ()
      let end' := t'8
      if end' > (Int.ofNat dest.size) then
        throw ()
      for column in Rs.rangeI (0 : Int) len do
        dest := Rs.setIdx dest (dst + column) (Rs.idx from' column)
  return dest

@[nospecialize] def Gen.projections.gridshift.geotiff.samples.to_f32_written {α : Type} [Num α] (decoded : (Gen.outside.Decoded α)) : (Except Unit (Array α)) :=
  match decoded with | Gen.outside.Decoded.U16 values => .ok (values.map (fun (value : Int) => Num.toF32 (Num.ofInt value : α))) | Gen.outside.Decoded.I16 values => .ok (values.map (fun (value : Int) => Num.toF32 (Num.ofInt value : α))) | Gen.outside.Decoded.U32 values => .ok (values.map (Gen.projections.gridshift.geotiff.samples.f32_from_u32 (α := α))) | Gen.outside.Decoded.I32 values => .ok (values.map (Gen.projections.gridshift.geotiff.samples.f32_from_i32 (α := α))) | Gen.outside.Decoded.F32 values => .ok values | Gen.outside.Decoded.F64 values => .ok (values.map (Gen.projections.gridshift.geotiff.samples.f32_from_f64 (α := α))) | _ => .error ()

end ProjModel
