-- Written by formal/extract from src/projections/gridshift/geotiff/coded.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.outside
import ProjModel.Gen.projections.gridshift.tiles.s00
import ProjModel.Gen.projections.tiff_codec
import ProjModel.Gen.projections.tiff_codec.predictor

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

opaque Gen.projections.gridshift.geotiff.coded.chunk_bytes {α : Type} [Num α] (a0 : Gen.outside.File) (a1 : Int) (a2 : Int) : (Except Unit ((Array Int) × Gen.outside.File))

def Gen.projections.gridshift.geotiff.coded.lzw_predictor {α : Type} [Num α] (predictor : Int) (bits : Int) (format : Int) : (Option Gen.projections.tiff_codec.predictor.Predictor) :=
  (let t'1 := predictor; match t'1 with | 1 => some Gen.projections.tiff_codec.predictor.Predictor.Plain | 2 => (if (((decide ((format = (1 : Int)) ∨ (format = (2 : Int)))) = true) ∧ ((decide ((bits = (16 : Int)) ∨ (bits = (32 : Int)))) = true)) then (some Gen.projections.tiff_codec.predictor.Predictor.Horizontal) else (match t'1 with | 3 => (if ((format = (3 : Int)) ∧ ((decide ((bits = (32 : Int)) ∨ (bits = (64 : Int)))) = true)) then (some Gen.projections.tiff_codec.predictor.Predictor.Float) else (match t'1 with | _ => none)) | _ => (match t'1 with | _ => none))) | _ => (match t'1 with | 3 => (if ((format = (3 : Int)) ∧ ((decide ((bits = (32 : Int)) ∨ (bits = (64 : Int)))) = true)) then (some Gen.projections.tiff_codec.predictor.Predictor.Float) else (match t'1 with | _ => none)) | _ => (match t'1 with | _ => none)))

def Gen.projections.gridshift.geotiff.coded.coded_of {α : Type} [Num α] (compression : Int) (predictor : Int) (bits : Int) (format : Int) : (Option Gen.projections.gridshift.tiles.Coded) :=
  (let t'1 := (compression, predictor); match t'1 with | (5, part__3) => (if ((1 : Int) ≤ part__3 ∧ part__3 ≤ (3 : Int)) then (Option.map Gen.projections.gridshift.tiles.Coded.Lzw ((Gen.projections.gridshift.geotiff.coded.lzw_predictor (α := α)) predictor bits format)) else (match t'1 with | (32773, part__5) => (if ((1 : Int) ≤ part__5 ∧ part__5 ≤ (3 : Int)) then (some Gen.projections.gridshift.tiles.Coded.PackBits) else (match t'1 with | _ => none)) | _ => (match t'1 with | _ => none))) | _ => (match t'1 with | (32773, part__7) => (if ((1 : Int) ≤ part__7 ∧ part__7 ≤ (3 : Int)) then (some Gen.projections.gridshift.tiles.Coded.PackBits) else (match t'1 with | _ => none)) | _ => (match t'1 with | _ => none)))

def Gen.projections.gridshift.geotiff.coded.is_undecoded {α : Type} [Num α] (compression : Int) : Bool :=
  decide ((compression = (2 : Int)) ∨ (compression = (3 : Int)) ∨ (compression = (4 : Int)) ∨ (compression = (7 : Int)))

end ProjModel
