-- Written by formal/extract from src/projections/legacy.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.ellipsoid

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

def Gen.engine.legacy.number {α : Type} [Num α] (value : α) : String :=
  Num.fixed 16 value

def Gen.engine.legacy.wgs84_earth {α : Type} [Num α] (earth : (Gen.ellipsoid.Ellipsoid α)) : Bool :=
  (decide ((Num.abs ((Gen.ellipsoid.Ellipsoid.a' (α := α) earth) - (6378137.0 : α))) < (1.0e-8 : α))) && (decide ((Num.abs ((Gen.ellipsoid.Ellipsoid.es' (α := α) earth) - (0.0066943799901413 : α))) < (1.0e-15 : α)))

end ProjModel
