-- Written by formal/extract from src/projections/gridshift/geotiff/coded.rs. Do not edit.
import ProjModel.Text
import ProjModel.Gen.projections.gridshift.tiles
import ProjModel.Gen.projections.tiff_codec
import ProjModel.Gen.projections.tiff_codec.predictor

set_option linter.unusedVariables false
set_option maxRecDepth 100000

namespace ProjModel

namespace Gen.projections.gridshift.geotiff.coded

structure Whole where
  size : (Int × Int)
  spp : Int
  storage : Gen.projections.gridshift.tiles.Storage
  bits : Int
  format : Int
  order : Gen.projections.tiff_codec.ByteOrder
deriving Inhabited, Repr, DecidableEq

def lzw_predictor {α : Type} [Num α] (predictor : Int) (bits : Int) (format : Int) : (Option Gen.projections.tiff_codec.predictor.Predictor) :=
  if predictor = (1 : Int) then (some Gen.projections.tiff_codec.predictor.Predictor.Plain) else if (predictor = (2 : Int)) ∧ (((decide ((format = (1 : Int)) ∨ (format = (2 : Int)))) = true) ∧ ((decide ((bits = (16 : Int)) ∨ (bits = (32 : Int)))) = true)) then (some Gen.projections.tiff_codec.predictor.Predictor.Horizontal) else if (predictor = (3 : Int)) ∧ ((format = (3 : Int)) ∧ ((decide ((bits = (32 : Int)) ∨ (bits = (64 : Int)))) = true)) then (some Gen.projections.tiff_codec.predictor.Predictor.Float) else none

def coded_of {α : Type} [Num α] (compression : Int) (predictor : Int) (bits : Int) (format : Int) : (Option Gen.projections.gridshift.tiles.Coded) :=
  if ((compression, predictor).1 = (5 : Int)) ∧ ((1 : Int) ≤ (compression, predictor).2 ∧ (compression, predictor).2 ≤ (3 : Int)) then (Option.map Gen.projections.gridshift.tiles.Coded.Lzw ((Gen.projections.gridshift.geotiff.coded.lzw_predictor (α := α)) predictor bits format)) else if ((compression, predictor).1 = (32773 : Int)) ∧ ((1 : Int) ≤ (compression, predictor).2 ∧ (compression, predictor).2 ≤ (3 : Int)) then (some Gen.projections.gridshift.tiles.Coded.PackBits) else none

def is_undecoded {α : Type} [Num α] (compression : Int) : Bool :=
  decide ((compression = (2 : Int)) ∨ (compression = (3 : Int)) ∨ (compression = (4 : Int)) ∨ (compression = (7 : Int)))

end Gen.projections.gridshift.geotiff.coded

end ProjModel
