-- Written by formal/extract from src/error.rs. Do not edit.
import ProjModel.World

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

@[nospecialize] def Gen.error.EllipsoidError.fmt {α : Type} [Num α] (self : Gen.error.EllipsoidError) (f : String) : (Except Unit String) := do
  let mut f := f
  let t'1 := f
  f := f ++ (match self with | Gen.error.EllipsoidError.NonFiniteParameter => "ellipsoid parameter is not finite" | Gen.error.EllipsoidError.NonPositiveSemiMajorAxis => "semi-major axis must be positive" | Gen.error.EllipsoidError.InvalidFlattening => "inverse flattening must be greater than 1")
  .ok ()
  return f

@[nospecialize] def Gen.error.ProjectionError.fmt {α : Type} [Num α] (self : Gen.error.ProjectionError) (f : String) : (Except Unit String) := do
  let mut f := f
  let t'1 := f
  f := f ++ (match self with | Gen.error.ProjectionError.NonFinite => "coordinate or parameter is not finite" | Gen.error.ProjectionError.InvalidLatitude => "latitude is outside [-90, 90]" | Gen.error.ProjectionError.InvalidScale => "scale factor must be finite and non-zero" | Gen.error.ProjectionError.InvalidZone => "UTM zone must be in 1..=60" | Gen.error.ProjectionError.OutsideDomain => "point is outside the projection domain" | Gen.error.ProjectionError.InvalidParallel => "standard parallels are invalid" | Gen.error.ProjectionError.DegenerateCone => "cone constant is degenerate")
  .ok ()
  return f

end ProjModel
