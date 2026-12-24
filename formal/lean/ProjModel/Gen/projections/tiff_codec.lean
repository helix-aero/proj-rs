-- Written by formal/extract from src/projections/tiff_codec/mod.rs. Do not edit.
import ProjModel.World

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

inductive Gen.projections.tiff_codec.ByteOrder where
  | Little
  | Big
deriving Inhabited, Repr, DecidableEq
def Gen.projections.tiff_codec.ByteOrder.toIdx : Gen.projections.tiff_codec.ByteOrder → Int
  | .Little => 0
  | .Big => 1

end ProjModel
