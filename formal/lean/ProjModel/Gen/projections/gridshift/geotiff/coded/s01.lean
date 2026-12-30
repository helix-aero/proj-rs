-- Written by formal/extract from src/projections/gridshift/geotiff/coded.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.outside.s00
import ProjModel.Gen.projections.gridshift.geotiff.coded.s00
import ProjModel.Gen.projections.gridshift.tiles.s00
import ProjModel.Gen.projections.tiff_codec

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

structure Gen.projections.gridshift.geotiff.coded.Whole where
  size : (Int × Int)
  spp : Int
  storage : Gen.projections.gridshift.tiles.Storage
  bits : Int
  format : Int
  order : Gen.projections.tiff_codec.ByteOrder
deriving Inhabited, Repr, DecidableEq

@[nospecialize] def Gen.projections.gridshift.geotiff.coded.coded_of {α : Type} [Num α] (compression : Int) (predictor : Int) (bits : Int) (format : Int) : (Option Gen.projections.gridshift.tiles.Coded) :=
  (let t'1 := (compression, predictor); match t'1 with | (5, part__3) => (if ((1 : Int) ≤ part__3 ∧ part__3 ≤ (3 : Int)) then (Option.map Gen.projections.gridshift.tiles.Coded.Lzw ((Gen.projections.gridshift.geotiff.coded.lzw_predictor (α := α)) predictor bits format)) else (match t'1 with | (32773, part__5) => (if ((1 : Int) ≤ part__5 ∧ part__5 ≤ (3 : Int)) then (some Gen.projections.gridshift.tiles.Coded.PackBits) else (match t'1 with | _ => none)) | _ => (match t'1 with | _ => none))) | _ => (match t'1 with | (32773, part__7) => (if ((1 : Int) ≤ part__7 ∧ part__7 ≤ (3 : Int)) then (some Gen.projections.gridshift.tiles.Coded.PackBits) else (match t'1 with | _ => none)) | _ => (match t'1 with | _ => none)))

@[nospecialize] def Gen.projections.gridshift.geotiff.coded.chunk_bytes_written {α : Type} [Num α] (reader : Gen.outside.File) (offset : Int) (size : Int) : (Except Unit ((Array Int) × Gen.outside.File)) := do
  let mut reader := reader
  let t'3 := Gen.outside.File.seek (α := α) reader (Gen.outside.SeekFrom.Start offset)
  match t'3 with
  | .ok (t'1, t'2) =>
    reader := t'2
  | .error _ => pure ()
  let t'4 ← Except.mapError (fun (_ : Gen.outside.IoError) => ()) (Except.map (fun x => x.1) t'3)
  let t'5 ← Except.mapError (fun (_ : Unit) => ()) (if 0 ≤ size ∧ size ≤ (2 ^ 64 - 1) then Except.ok size else Except.error ())
  let (t'6, t'7) := Gen.outside.File.read_at_most (α := α) reader t'5
  reader := t'7
  let bytes := t'6
  if (Int.ofNat bytes.size) ≠ size then
    throw ()
  return (bytes, reader)

end ProjModel
