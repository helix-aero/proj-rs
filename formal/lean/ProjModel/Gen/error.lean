-- Written by formal/extract from src/error.rs. Do not edit.
import ProjModel.Text

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

inductive Gen.error.EllipsoidError where
  | NonFiniteParameter
  | NonPositiveSemiMajorAxis
  | InvalidFlattening
deriving Inhabited, Repr, DecidableEq
def Gen.error.EllipsoidError.toIdx : Gen.error.EllipsoidError → Int
  | .NonFiniteParameter => 0
  | .NonPositiveSemiMajorAxis => 1
  | .InvalidFlattening => 2

inductive Gen.error.ProjectionError where
  | NonFinite
  | InvalidLatitude
  | InvalidScale
  | InvalidZone
  | OutsideDomain
  | InvalidParallel
  | DegenerateCone
deriving Inhabited, Repr, DecidableEq
def Gen.error.ProjectionError.toIdx : Gen.error.ProjectionError → Int
  | .NonFinite => 0
  | .InvalidLatitude => 1
  | .InvalidScale => 2
  | .InvalidZone => 3
  | .OutsideDomain => 4
  | .InvalidParallel => 5
  | .DegenerateCone => 6

end ProjModel
