-- Written by formal/extract from src/projections/gridshift/geotiff/coded.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.projections.tiff_codec.predictor

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.projections.gridshift.geotiff.coded.lzw_predictor {α : Type} [Num α] (predictor : Int) (bits : Int) (format : Int) : (Option Gen.projections.tiff_codec.predictor.Predictor) :=
  (let t'1 := predictor; match t'1 with | 1 => some Gen.projections.tiff_codec.predictor.Predictor.Plain | 2 => (if (((decide ((format = (1 : Int)) ∨ (format = (2 : Int)))) = true) ∧ ((decide ((bits = (16 : Int)) ∨ (bits = (32 : Int)))) = true)) then (some Gen.projections.tiff_codec.predictor.Predictor.Horizontal) else (match t'1 with | 3 => (if ((format = (3 : Int)) ∧ ((decide ((bits = (32 : Int)) ∨ (bits = (64 : Int)))) = true)) then (some Gen.projections.tiff_codec.predictor.Predictor.Float) else (match t'1 with | _ => none)) | _ => (match t'1 with | _ => none))) | _ => (match t'1 with | 3 => (if ((format = (3 : Int)) ∧ ((decide ((bits = (32 : Int)) ∨ (bits = (64 : Int)))) = true)) then (some Gen.projections.tiff_codec.predictor.Predictor.Float) else (match t'1 with | _ => none)) | _ => (match t'1 with | _ => none)))

@[nospecialize] def Gen.projections.gridshift.geotiff.coded.chunk_bytes {α : Type} [Num α] (reader : (Array Int)) (offset : Int) (size : Int) : (Except Unit (Array Int)) := do
  let from' := offset
  if (from' + size) > (Int.ofNat reader.size) then
    throw ()
  return Rs.slice reader from' (from' + size)

@[nospecialize] def Gen.projections.gridshift.geotiff.coded.is_undecoded {α : Type} [Num α] (compression : Int) : Bool :=
  decide ((compression = (2 : Int)) ∨ (compression = (3 : Int)) ∨ (compression = (4 : Int)) ∨ (compression = (7 : Int)))

end ProjModel
