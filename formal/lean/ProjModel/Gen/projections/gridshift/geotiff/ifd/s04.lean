-- Written by formal/extract from src/projections/gridshift/geotiff/ifd.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.grid_file.s03
import ProjModel.Gen.projections.tiff_codec

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

inductive Gen.projections.gridshift.geotiff.ifd.Mode (α : Type) where
  | Eager (order : Gen.projections.tiff_codec.ByteOrder)
  | Lazy (file : (Gen.grid_file.GridFile α)) (order : Gen.projections.tiff_codec.ByteOrder) (ifd : Int)
deriving Inhabited

end ProjModel
