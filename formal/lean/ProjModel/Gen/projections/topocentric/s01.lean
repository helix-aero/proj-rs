-- Written by formal/extract from src/projections/topocentric.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.engine.s00
import ProjModel.Gen.projections.topocentric.s00

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.projections.topocentric.Topo.forward {α : Type} [Num α] (self : (Gen.projections.topocentric.Topo α)) (coord : (Gen.engine.Coord α)) : (Except Gen.engine.TransformError (Gen.engine.Coord α)) := do
  if (((Num.isNan coord.x) = true) ∨ ((Num.isNan coord.y) = true)) ∨ ((Num.isNan coord.z) = true) then
    return ({ x := (Num.nan : α), y := (Num.nan : α), z := (Num.nan : α), t := coord.t } : (Gen.engine.Coord α))
  let dx := coord.x - self.x0
  let dy := coord.y - self.y0
  let dz := coord.z - self.z0
  return ({ x := ((-dx) * self.sinlam) + (dy * self.coslam), y := ((((-dx) * self.sinphi) * self.coslam) - ((dy * self.sinphi) * self.sinlam)) + (dz * self.cosphi), z := (((dx * self.cosphi) * self.coslam) + ((dy * self.cosphi) * self.sinlam)) + (dz * self.sinphi), t := coord.t } : (Gen.engine.Coord α))

@[nospecialize] def Gen.projections.topocentric.Topo.input_kind {α : Type} [Num α] (self : (Gen.projections.topocentric.Topo α)) : Gen.engine.IoKind :=
  Gen.engine.IoKind.Cartesian

@[nospecialize] def Gen.projections.topocentric.Topo.inverse {α : Type} [Num α] (self : (Gen.projections.topocentric.Topo α)) (coord : (Gen.engine.Coord α)) : (Except Gen.engine.TransformError (Gen.engine.Coord α)) := do
  if (((Num.isNan coord.x) = true) ∨ ((Num.isNan coord.y) = true)) ∨ ((Num.isNan coord.z) = true) then
    return ({ x := (Num.nan : α), y := (Num.nan : α), z := (Num.nan : α), t := coord.t } : (Gen.engine.Coord α))
  let (x, y, z) := (coord.x, coord.y, coord.z)
  return ({ x := ((self.x0 - (x * self.sinlam)) - ((y * self.sinphi) * self.coslam)) + ((z * self.cosphi) * self.coslam), y := ((self.y0 + (x * self.coslam)) - ((y * self.sinphi) * self.sinlam)) + ((z * self.cosphi) * self.sinlam), z := (self.z0 + (y * self.cosphi)) + (z * self.sinphi), t := coord.t } : (Gen.engine.Coord α))

@[nospecialize] def Gen.projections.topocentric.Topo.output_kind {α : Type} [Num α] (self : (Gen.projections.topocentric.Topo α)) : Gen.engine.IoKind :=
  Gen.engine.IoKind.Cartesian

end ProjModel
