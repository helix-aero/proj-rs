-- Written by formal/extract from src/version.rs. Do not edit.
import ProjModel.World

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.version.MAJOR {α : Type} [Num α] : Int :=
  (9 : Int)

@[nospecialize] def Gen.version.MINOR {α : Type} [Num α] : Int :=
  (9 : Int)

@[nospecialize] def Gen.version.PATCH {α : Type} [Num α] : Int :=
  (1 : Int)

@[nospecialize] def Gen.version.compute {α : Type} [Num α] (major : Int) (minor : Int) (patch : Int) : Int :=
  Rs.imax 0 (Rs.imin (2 ^ 32 - 1) ((Rs.imax 0 (Rs.imin (2 ^ 32 - 1) ((Rs.imax 0 (Rs.imin (2 ^ 32 - 1) (major * (10000 : Int)))) + (Rs.imax 0 (Rs.imin (2 ^ 32 - 1) (minor * (100 : Int))))))) + patch))

@[nospecialize] def Gen.version.NUMBER {α : Type} [Num α] : Int :=
  (Gen.version.compute (α := α)) (Gen.version.MAJOR (α := α) : Int) (Gen.version.MINOR (α := α) : Int) (Gen.version.PATCH (α := α) : Int)

@[nospecialize] def Gen.version.at_least {α : Type} [Num α] (major : Int) (minor : Int) (patch : Int) : Bool :=
  decide ((Gen.version.NUMBER (α := α) : Int) ≥ ((Gen.version.compute (α := α)) major minor patch))

end ProjModel
