-- Written by formal/extract from src/version.rs. Do not edit.
import ProjModel.Text

set_option linter.unusedVariables false
set_option maxRecDepth 100000

namespace ProjModel

namespace Gen.version

def MAJOR {α : Type} [Num α] : Int :=
  (9 : Int)

def MINOR {α : Type} [Num α] : Int :=
  (9 : Int)

def PATCH {α : Type} [Num α] : Int :=
  (1 : Int)

def compute {α : Type} [Num α] (major : Int) (minor : Int) (patch : Int) : Int :=
  ((major * (10000 : Int)) + (minor * (100 : Int))) + patch

def NUMBER {α : Type} [Num α] : Int :=
  (Gen.version.compute (α := α)) (Gen.version.MAJOR (α := α) : Int) (Gen.version.MINOR (α := α) : Int) (Gen.version.PATCH (α := α) : Int)

def at_least {α : Type} [Num α] (major : Int) (minor : Int) (patch : Int) : Bool :=
  decide ((Gen.version.NUMBER (α := α) : Int) ≥ ((Gen.version.compute (α := α)) major minor patch))

end Gen.version

end ProjModel
