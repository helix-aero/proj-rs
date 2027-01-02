-- Written by formal/extract from src/iso19111/proj_crs.rs. Do not edit.
import ProjModel.World

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

inductive Gen.iso19111.proj_crs.PseudoMercator where
  | Web
  | Other
deriving Inhabited, Repr, DecidableEq
def Gen.iso19111.proj_crs.PseudoMercator.toIdx : Gen.iso19111.proj_crs.PseudoMercator → Int
  | .Web => 0
  | .Other => 1

end ProjModel
