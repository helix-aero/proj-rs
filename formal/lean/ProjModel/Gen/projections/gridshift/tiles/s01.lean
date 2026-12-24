-- Written by formal/extract from src/projections/gridshift/tiles.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.engine.s00
import ProjModel.Gen.projections.gridshift.geotiff.samples.s00
import ProjModel.Gen.projections.gridshift.tiles.s00
import ProjModel.Gen.projections.tiff_codec.lzw
import ProjModel.Gen.projections.tiff_codec.packbits
import ProjModel.Gen.projections.tiff_codec.predictor

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

def Gen.projections.gridshift.tiles.with_tiles_watch {α : Type} [Num α] {T' : Type} [Inhabited T'] (body : (Unit → (Except Gen.engine.TransformError T'))) : ((Except Gen.engine.TransformError T') × Bool) :=
  (body (), false)

def Gen.projections.gridshift.tiles.with_tiles {α : Type} [Num α] {T' : Type} [Inhabited T'] (body : (Unit → (Except Gen.engine.TransformError T'))) : (Except Gen.engine.TransformError T') :=
  body ()

def Gen.projections.gridshift.tiles.read_samples {α : Type} [Num α] {T' : Type} [Inhabited T'] (body : (Unit → (Option T'))) : (Option T') :=
  ((Gen.projections.gridshift.tiles.with_tiles (α := α)) (fun (_ : Unit) => .ok (body ())) : (Except Gen.engine.TransformError (Option T'))).toOption.join

def Gen.projections.gridshift.tiles.decode_coded {α : Type} [Num α] (bytes : (Array Int)) (coded : Gen.projections.gridshift.tiles.Coded) (chunk : Gen.projections.gridshift.tiles.Chunk) : (Except Unit (Array α)) := do
  let t'1 ← Except.mapError (fun (_ : Unit) => ()) (if 0 ≤ (Int.tdiv chunk.bits (8 : Int)) ∧ (Int.tdiv chunk.bits (8 : Int)) ≤ (2 ^ 64 - 1) then Except.ok (Int.tdiv chunk.bits (8 : Int)) else Except.error ())
  let sample_size := t'1
  let t'2 ← Rs.okOr (Rs.checkedI 0 (2 ^ 64 - 1) (chunk.len * sample_size)) ()
  let expected := t'2
  let mut t'3 : (Array Int) := default
  match coded with
  | Gen.projections.gridshift.tiles.Coded.Lzw _ =>
    let t'5 ← (Gen.projections.tiff_codec.lzw.decode (α := α)) bytes expected
    t'3 := t'5
  | Gen.projections.gridshift.tiles.Coded.PackBits =>
    let t'7 ← (Gen.projections.tiff_codec.packbits.decode (α := α)) bytes expected
    t'3 := t'7
  let mut raw := t'3
  match coded with
  | Gen.projections.gridshift.tiles.Coded.Lzw predictor =>
    let t'9 ← Rs.okOr (Rs.checkedI 0 (2 ^ 64 - 1) (chunk.row_samples * sample_size)) ()
    let row_bytes := t'9
    let t'11 ← Gen.projections.tiff_codec.predictor.undo_predictor (α := α) raw row_bytes chunk.chunk_spp chunk.bits predictor chunk.order
    raw := t'11
  | _ =>
    pure ()
  let t'13 ← (Gen.projections.gridshift.geotiff.samples.raw_samples (α := α)) raw chunk.format chunk.bits chunk.order
  let values := t'13
  if (Int.ofNat values.size) ≠ chunk.len then
    throw ()
  return values

end ProjModel
