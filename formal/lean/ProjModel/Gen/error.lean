-- Written by formal/extract from src/error.rs. Do not edit.
import ProjModel.Text

set_option linter.unusedVariables false
set_option maxRecDepth 100000

namespace ProjModel

namespace Gen.error

inductive EllipsoidError where
  | NonFiniteParameter
  | NonPositiveSemiMajorAxis
  | InvalidFlattening
deriving Inhabited, Repr, DecidableEq
def EllipsoidError.toIdx : EllipsoidError → Int
  | .NonFiniteParameter => 0
  | .NonPositiveSemiMajorAxis => 1
  | .InvalidFlattening => 2

inductive ProjectionError where
  | NonFinite
  | InvalidLatitude
  | InvalidScale
  | InvalidZone
  | OutsideDomain
  | InvalidParallel
  | DegenerateCone
deriving Inhabited, Repr, DecidableEq
def ProjectionError.toIdx : ProjectionError → Int
  | .NonFinite => 0
  | .InvalidLatitude => 1
  | .InvalidScale => 2
  | .InvalidZone => 3
  | .OutsideDomain => 4
  | .InvalidParallel => 5
  | .DegenerateCone => 6

end Gen.error

end ProjModel
