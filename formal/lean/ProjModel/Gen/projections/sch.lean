-- Written by formal/extract from src/projections/sch.rs. Do not edit.
import ProjModel.Text
import ProjModel.Gen.context
import ProjModel.Gen.ellipsoid
import ProjModel.Gen.error

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

def Gen.projections.sch.extra_keys {α : Type} [Num α] (name : String) : (Option (Array String)) :=
  if name = "sch" then (some #["plat_0", "plon_0", "phdg_0", "h_0"]) else none

structure Gen.projections.sch.Sch (α : Type) where
  frame : (Gen.engine.Frame α)
  sphere : (Gen.ellipsoid.Ellipsoid α)
  rcurv : α
  offset : (Array α)
  rot : (Array α)
deriving Inhabited

def Gen.projections.sch.Sch.computes_height {α : Type} [Num α] (self : (Gen.projections.sch.Sch α)) : Bool :=
  true

def Gen.projections.sch.Sch.distance_ellipsoid {α : Type} [Num α] (self : (Gen.projections.sch.Sch α)) : (α × α) :=
  (Gen.ellipsoid.Ellipsoid.a' (α := α) self.frame.earth, Gen.ellipsoid.Ellipsoid.es' (α := α) self.frame.earth)

def Gen.projections.sch.Sch.forward {α : Type} [Num α] (self : (Gen.projections.sch.Sch α)) (coord : (Gen.engine.Coord α)) : (Except Gen.engine.TransformError (Gen.engine.Coord α)) := do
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

def Gen.projections.sch.Sch.input_kind {α : Type} [Num α] (self : (Gen.projections.sch.Sch α)) : Gen.engine.IoKind :=
  Gen.engine.IoKind.Angular

def Gen.projections.sch.Sch.inverse {α : Type} [Num α] (self : (Gen.projections.sch.Sch α)) (coord : (Gen.engine.Coord α)) : (Except Gen.engine.TransformError (Gen.engine.Coord α)) := do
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

def Gen.projections.sch.Sch.output_kind {α : Type} [Num α] (self : (Gen.projections.sch.Sch α)) : Gen.engine.IoKind :=
  Gen.engine.IoKind.Cartesian

def Gen.projections.sch.Sch.toStep {α : Type} [Num α] (self : (Gen.projections.sch.Sch α)) : (Gen.engine.Step α) where
  forward := Gen.projections.sch.Sch.forward (α := α) self
  inverse := Gen.projections.sch.Sch.inverse (α := α) self
  input_kind := Gen.projections.sch.Sch.input_kind (α := α) self
  output_kind := Gen.projections.sch.Sch.output_kind (α := α) self
  computes_height := Gen.projections.sch.Sch.computes_height (α := α) self

def Gen.projections.sch.build {α : Type} [Num α] (name : String) (params : Gen.engine.Params) (frame : (Gen.engine.Frame α)) : (Except Gen.engine.CreateError (Option (Gen.engine.Step α))) := do
  if name ≠ "sch" then
    return none
  let t'1 ← Gen.engine.Params.radians (α := α) params "plat_0"
  let t'2 ← Gen.engine.Params.radians (α := α) params "plat_0"
  let t'3 ← Rs.okOr t'2 (Gen.engine.CreateError.MissingArgument "plat_0")
  let plat := t'3
  let t'4 ← Gen.engine.Params.radians (α := α) params "plon_0"
  let t'5 ← Gen.engine.Params.radians (α := α) params "plon_0"
  let t'6 ← Rs.okOr t'5 (Gen.engine.CreateError.MissingArgument "plon_0")
  let plon := t'6
  let t'7 ← Gen.engine.Params.radians (α := α) params "phdg_0"
  let t'8 ← Gen.engine.Params.radians (α := α) params "phdg_0"
  let t'9 ← Rs.okOr t'8 (Gen.engine.CreateError.MissingArgument "phdg_0")
  let phdg := t'9
  let t'10 ← Gen.engine.Params.number (α := α) params "h_0"
  let h0 := t'10.getD (0.0 : α)
  let earth := frame.earth
  let (clt, slt) := (Num.cos plat, Num.sin plat)
  let (clo, slo) := (Num.cos plon, Num.sin plon)
  let (chdg, shdg) := (Num.cos phdg, Num.sin phdg)
  let temp := Num.sqrt ((1.0 : α) - (((Gen.ellipsoid.Ellipsoid.es' (α := α) earth) * slt) * slt))
  let reast := (Gen.ellipsoid.Ellipsoid.a' (α := α) earth) / temp
  let rnorth := ((Gen.ellipsoid.Ellipsoid.a' (α := α) earth) * ((1.0 : α) - (Gen.ellipsoid.Ellipsoid.es' (α := α) earth))) / (Num.powi temp (3 : Int))
  let rcurv := h0 + ((reast * rnorth) / (((reast * chdg) * chdg) + ((rnorth * shdg) * shdg)))
  let t'11 ← Except.mapError (fun (_ : Gen.error.EllipsoidError) => Gen.engine.CreateError.IllegalValue "h_0") ((Gen.ellipsoid.Ellipsoid.try_from_a_es (α := α)) rcurv (0.0 : α))
  let sphere := t'11
  let rot := #[clt * clo, ((-shdg) * slo) - ((slt * clo) * chdg), (slo * chdg) - ((slt * clo) * shdg), clt * slo, (clo * shdg) - ((slt * slo) * chdg), ((-clo) * chdg) - ((slt * slo) * shdg),
    slt, clt * chdg, clt * shdg]
  let (ox, oy, oz) := (Gen.engine.geodetic_to_cartesian (α := α)) earth plon plat h0
  let offset := #[ox - ((rcurv * clt) * clo), oy - ((rcurv * clt) * slo), oz - (rcurv * slt)]
  return some (Gen.projections.sch.Sch.toStep (α := α) ({ frame := frame, sphere := sphere, rcurv := rcurv, offset := offset, rot := rot } : (Gen.projections.sch.Sch α)))

end ProjModel
