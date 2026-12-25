-- Written by formal/extract from src/iso19111/niche.rs. Do not edit.
import ProjModel.World

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

inductive Gen.iso19111.niche.TemporalCsKind where
  | DateTime
  | Count
  | Measure
deriving Inhabited, Repr, DecidableEq
def Gen.iso19111.niche.TemporalCsKind.toIdx : Gen.iso19111.niche.TemporalCsKind → Int
  | .DateTime => 0
  | .Count => 1
  | .Measure => 2

inductive Gen.iso19111.niche.DerivedKind where
  | Geographic
  | Geodetic
  | Vertical
  | Engineering
  | Parametric
  | Temporal
deriving Inhabited, Repr, DecidableEq
def Gen.iso19111.niche.DerivedKind.toIdx : Gen.iso19111.niche.DerivedKind → Int
  | .Geographic => 0
  | .Geodetic => 1
  | .Vertical => 2
  | .Engineering => 3
  | .Parametric => 4
  | .Temporal => 5

@[nospecialize] def Gen.iso19111.niche.PROLEPTIC_GREGORIAN {α : Type} [Num α] : String :=
  "proleptic Gregorian"

@[nospecialize] def Gen.iso19111.niche.CALENDAR_PROLEPTIC_GREGORIAN {α : Type} [Num α] : String :=
  (Gen.iso19111.niche.PROLEPTIC_GREGORIAN (α := α) : String)

end ProjModel
