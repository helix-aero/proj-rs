-- Written by formal/extract from src/projections/gridshift/geotiff/coded.rs. Do not edit.
import ProjModel.World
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

end ProjModel
