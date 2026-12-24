-- Written by formal/extract from src/iso19111/crs_ops.rs. Do not edit.
import ProjModel.World

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

inductive Gen.iso19111.crs_ops.Wgs84Dynamic where
  | Static
  | TreatAsDynamic
deriving Inhabited, Repr, DecidableEq
def Gen.iso19111.crs_ops.Wgs84Dynamic.toIdx : Gen.iso19111.crs_ops.Wgs84Dynamic → Int
  | .Static => 0
  | .TreatAsDynamic => 1

end ProjModel
