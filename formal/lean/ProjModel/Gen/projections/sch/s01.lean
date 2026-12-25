-- Written by formal/extract from src/projections/sch.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.ellipsoid
import ProjModel.Gen.engine.s00

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

structure Gen.projections.sch.Sch (α : Type) where
  frame : (Gen.engine.Frame α)
  sphere : (Gen.ellipsoid.Ellipsoid α)
  rcurv : α
  offset : (Array α)
  rot : (Array α)
deriving Inhabited

@[nospecialize] def Gen.projections.sch.Sch.computes_height {α : Type} [Num α] (self : (Gen.projections.sch.Sch α)) : Bool :=
  true

@[nospecialize] def Gen.projections.sch.Sch.distance_ellipsoid {α : Type} [Num α] (self : (Gen.projections.sch.Sch α)) : (α × α) :=
  (Gen.ellipsoid.Ellipsoid.a' (α := α) self.frame.earth, Gen.ellipsoid.Ellipsoid.es' (α := α) self.frame.earth)

@[nospecialize] def Gen.projections.sch.Sch.forward {α : Type} [Num α] (self : (Gen.projections.sch.Sch α)) (coord : (Gen.engine.Coord α)) : (Except Gen.engine.TransformError (Gen.engine.Coord α)) := do
  let t'1 ← (Gen.engine.prepare_forward (α := α)) self.frame coord.x coord.y
  let (lam, phi) := t'1
  let (x, y, z) := (Gen.engine.geodetic_to_cartesian (α := α)) self.frame.earth lam phi coord.z
  let t'2 := self.offset
  let ox := Rs.idx t'2 0
  let oy := Rs.idx t'2 1
  let oz := Rs.idx t'2 2
  let (dx, dy, dz) := (x - ox, y - oy, z - oz)
  let r := self.rot
  let px := (((Rs.idx r (0 : Int)) * dx) + ((Rs.idx r (3 : Int)) * dy)) + ((Rs.idx r (6 : Int)) * dz)
  let py := (((Rs.idx r (1 : Int)) * dx) + ((Rs.idx r (4 : Int)) * dy)) + ((Rs.idx r (7 : Int)) * dz)
  let pz := (((Rs.idx r (2 : Int)) * dx) + ((Rs.idx r (5 : Int)) * dy)) + ((Rs.idx r (8 : Int)) * dz)
  let (slam, sphi, height) := (Gen.engine.cartesian_to_geodetic (α := α)) self.sphere px py pz
  let frame := self.frame
  return ({ x := frame.fr_meter * ((self.rcurv * slam) + frame.x0), y := frame.fr_meter * ((self.rcurv * sphi) + frame.y0), z := frame.vfr_meter * (height + frame.z0), t := coord.t } : (Gen.engine.Coord α))

@[nospecialize] def Gen.projections.sch.Sch.input_kind {α : Type} [Num α] (self : (Gen.projections.sch.Sch α)) : Gen.engine.IoKind :=
  Gen.engine.IoKind.Angular

@[nospecialize] def Gen.projections.sch.Sch.inverse {α : Type} [Num α] (self : (Gen.projections.sch.Sch α)) (coord : (Gen.engine.Coord α)) : (Except Gen.engine.TransformError (Gen.engine.Coord α)) := do
  let frame := self.frame
  let x := (frame.to_meter * coord.x) - frame.x0
  let y := (frame.to_meter * coord.y) - frame.y0
  let z := (frame.vto_meter * coord.z) - frame.z0
  let (sx, sy, sz) := (Gen.engine.geodetic_to_cartesian (α := α)) self.sphere (x / self.rcurv) (y / self.rcurv) z
  let r := self.rot
  let t'1 := self.offset
  let ox := Rs.idx t'1 0
  let oy := Rs.idx t'1 1
  let oz := Rs.idx t'1 2
  let gx := ((((Rs.idx r (0 : Int)) * sx) + ((Rs.idx r (1 : Int)) * sy)) + ((Rs.idx r (2 : Int)) * sz)) + ox
  let gy := ((((Rs.idx r (3 : Int)) * sx) + ((Rs.idx r (4 : Int)) * sy)) + ((Rs.idx r (5 : Int)) * sz)) + oy
  let gz := ((((Rs.idx r (6 : Int)) * sx) + ((Rs.idx r (7 : Int)) * sy)) + ((Rs.idx r (8 : Int)) * sz)) + oz
  let (lam, phi, height) := (Gen.engine.cartesian_to_geodetic (α := α)) self.frame.earth gx gy gz
  let (lam'2, phi'3) := (Gen.engine.finish_angular (α := α)) self.frame lam phi
  return ({ x := lam'2, y := phi'3, z := height, t := coord.t } : (Gen.engine.Coord α))

@[nospecialize] def Gen.projections.sch.Sch.output_kind {α : Type} [Num α] (self : (Gen.projections.sch.Sch α)) : Gen.engine.IoKind :=
  Gen.engine.IoKind.Cartesian

end ProjModel
