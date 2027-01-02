-- Written by formal/extract from src/projections/legacy.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.ellipsoid

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.engine.legacy.wgs84_earth {α : Type} [Num α] (earth : (Gen.ellipsoid.Ellipsoid α)) : Bool :=
  (decide ((Num.abs ((Gen.ellipsoid.Ellipsoid.a' (α := α) earth) - (6378137.0 : α))) < (1.0e-8 : α))) && (decide ((Num.abs ((Gen.ellipsoid.Ellipsoid.es' (α := α) earth) - (0.0066943799901413 : α))) < (1.0e-15 : α)))

@[nospecialize] def Gen.engine.legacy.quoted {α : Type} [Num α] (grids : String) : String :=
  if (Rs.contains grids (Rs.pFn (fun (x__ : Char) => Rs.isWs x__))) = true then ("\"" ++ grids ++ "\"") else grids

end ProjModel
