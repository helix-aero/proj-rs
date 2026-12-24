-- Written by formal/extract from src/iso19111/niche.rs. Do not edit.
import ProjModel.Text
import ProjModel.Gen.iso19111.buildop

set_option linter.unusedVariables false
set_option maxRecDepth 100000

namespace ProjModel

namespace Gen.iso19111.niche

def PROLEPTIC_GREGORIAN {α : Type} [Num α] : String :=
  "proleptic Gregorian"

def CALENDAR_PROLEPTIC_GREGORIAN {α : Type} [Num α] : String :=
  (Gen.iso19111.niche.PROLEPTIC_GREGORIAN (α := α) : String)

inductive DerivedKind where
  | Geographic
  | Geodetic
  | Vertical
  | Engineering
  | Parametric
  | Temporal
deriving Inhabited, Repr, DecidableEq
def DerivedKind.toIdx : DerivedKind → Int
  | .Geographic => 0
  | .Geodetic => 1
  | .Vertical => 2
  | .Engineering => 3
  | .Parametric => 4
  | .Temporal => 5

inductive TemporalCsKind where
  | DateTime
  | Count
  | Measure
deriving Inhabited, Repr, DecidableEq
def TemporalCsKind.toIdx : TemporalCsKind → Int
  | .DateTime => 0
  | .Count => 1
  | .Measure => 2

def parametric_unit {α : Type} [Num α] (name : String) (factor : α) : (Gen.iso19111.model.UnitOfMeasure α) :=
  (Gen.iso19111.model.UnitOfMeasure.new (α := α)) name factor Gen.iso19111.model.UnitKind.Parametric

end Gen.iso19111.niche

end ProjModel
