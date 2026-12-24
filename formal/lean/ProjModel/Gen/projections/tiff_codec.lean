-- Written by formal/extract from src/projections/tiff_codec/mod.rs. Do not edit.
import ProjModel.Base

set_option linter.unusedVariables false
set_option maxRecDepth 100000

namespace ProjModel

namespace Gen.projections.tiff_codec

inductive ByteOrder where
  | Little
  | Big
deriving Inhabited, Repr, DecidableEq
def ByteOrder.toIdx : ByteOrder → Int
  | .Little => 0
  | .Big => 1

end Gen.projections.tiff_codec

end ProjModel
