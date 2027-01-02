-- Written by formal/extract from src/projections/nsper.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.ellipsoid
import ProjModel.Gen.engine.s00
import ProjModel.Gen.projections.nsper.s00

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

structure Gen.projections.nsper.Perspective (α : Type) where
  frame : (Gen.engine.Frame α)
  origin : (Array α)
  sin_phi0 : α
  cos_phi0 : α
  h : α
  eye_height : α
deriving Inhabited

@[nospecialize] def Gen.projections.nsper.Perspective.new {α : Type} [Num α] (frame : (Gen.engine.Frame α)) (h : α) (origin_height : α) : (Except Gen.engine.CreateError (Gen.projections.nsper.Perspective α)) := do
  if ¬ ((h > (0.0 : α)) ∧ ((Num.isFinite h) = true)) then
    throw ((Gen.engine.CreateError.illegal (α := α)) "Invalid value for h")
  let (x, y, z) := (Gen.engine.geodetic_to_cartesian (α := α)) frame.earth (0.0 : α) frame.phi0 origin_height
  return ({ frame := frame, origin := #[x, y, z], sin_phi0 := Num.sin frame.phi0, cos_phi0 := Num.cos frame.phi0, h := h, eye_height := origin_height + h } : (Gen.projections.nsper.Perspective α))

@[nospecialize] def Gen.projections.nsper.Perspective.distance_ellipsoid {α : Type} [Num α] (self : (Gen.projections.nsper.Perspective α)) : (α × α) :=
  (Gen.ellipsoid.Ellipsoid.a' (α := α) self.frame.earth, Gen.ellipsoid.Ellipsoid.es' (α := α) self.frame.earth)

@[nospecialize] def Gen.projections.nsper.Perspective.up {α : Type} [Num α] (self : (Gen.projections.nsper.Perspective α)) (place : (Array α)) : α :=
  (((Rs.idx place (0 : Int)) - (Rs.idx self.origin (0 : Int))) * self.cos_phi0) + (((Rs.idx place (2 : Int)) - (Rs.idx self.origin (2 : Int))) * self.sin_phi0)

@[nospecialize] def Gen.projections.nsper.Perspective.geocentric {α : Type} [Num α] (self : (Gen.projections.nsper.Perspective α)) (p'1 : (Array α)) : (Array α) := Id.run do
  let east := Rs.idx p'1 0
  let north := Rs.idx p'1 1
  let up := Rs.idx p'1 2
  let t'1 := self.origin
  let x := Rs.idx t'1 0
  let y := Rs.idx t'1 1
  let z := Rs.idx t'1 2
  return #[(x - (north * self.sin_phi0)) + (up * self.cos_phi0), y + east, (z + (north * self.cos_phi0)) + (up * self.sin_phi0)]

@[nospecialize] def Gen.projections.nsper.Perspective.viewpoint {α : Type} [Num α] (self : (Gen.projections.nsper.Perspective α)) : (Array α) :=
  Gen.projections.nsper.Perspective.geocentric (α := α) self #[(0.0 : α), (0.0 : α), self.h]

@[nospecialize] def Gen.projections.nsper.Perspective.sees {α : Type} [Num α] (self : (Gen.projections.nsper.Perspective α)) (place : (Array α)) (normal : (Array α)) : Bool := Id.run do
  let eye := Gen.projections.nsper.Perspective.viewpoint (α := α) self
  if ((Gen.projections.nsper.dot (α := α)) normal #[(Rs.idx eye (0 : Int)) - (Rs.idx place (0 : Int)), (Rs.idx eye (1 : Int)) - (Rs.idx place (1 : Int)), (Rs.idx eye (2 : Int)) - (Rs.idx place (2 : Int))]) > (0.0 : α) then
    return true
  let (a, b) := (Gen.ellipsoid.Ellipsoid.a' (α := α) self.frame.earth, Gen.ellipsoid.Ellipsoid.b (α := α) self.frame.earth)
  let from' := #[(Rs.idx eye (0 : Int)) / a, (Rs.idx eye (1 : Int)) / a, (Rs.idx eye (2 : Int)) / b]
  let ray := #[((Rs.idx place (0 : Int)) / a) - (Rs.idx from' (0 : Int)), ((Rs.idx place (1 : Int)) / a) - (Rs.idx from' (1 : Int)), ((Rs.idx place (2 : Int)) / b) - (Rs.idx from' (2 : Int))]
  let nearest := Rs.clampF ((-((Gen.projections.nsper.dot (α := α)) from' ray)) / ((Gen.projections.nsper.dot (α := α)) ray ray)) (0.0 : α) (1.0 : α)
  let near := #[(Rs.idx from' (0 : Int)) + (nearest * (Rs.idx ray (0 : Int))), (Rs.idx from' (1 : Int)) + (nearest * (Rs.idx ray (1 : Int))), (Rs.idx from' (2 : Int)) + (nearest * (Rs.idx ray (2 : Int)))]
  return (decide ((Gen.projections.nsper.Perspective.up (α := α) self place) < self.h)) && (decide (((Gen.projections.nsper.dot (α := α)) near near) ≥ (1.0 : α)))

@[nospecialize] def Gen.projections.nsper.Perspective.forward {α : Type} [Num α] (self : (Gen.projections.nsper.Perspective α)) (coord : (Gen.engine.Coord α)) : (Except Gen.engine.TransformError (Gen.engine.Coord α)) := do
  let frame := self.frame
  let t'1 ← (Gen.engine.prepare_forward (α := α)) frame coord.x coord.y
  let (lam, phi) := t'1
  let (x, y, z) := (Gen.engine.geodetic_to_cartesian (α := α)) frame.earth lam phi coord.z
  if ¬ ((Gen.projections.nsper.Perspective.sees (α := α) self #[x, y, z] ((Gen.projections.nsper.vertical (α := α)) lam phi)) = true) then
    throw Gen.engine.TransformError.OutsideDomain
  let t'2 := self.origin
  let ox := Rs.idx t'2 0
  let oy := Rs.idx t'2 1
  let oz := Rs.idx t'2 2
  let (dx, dy, dz) := (x - ox, y - oy, z - oz)
  let north := (dz * self.cos_phi0) - (dx * self.sin_phi0)
  let scale := self.h / (self.h - (Gen.projections.nsper.Perspective.up (α := α) self #[x, y, z]))
  return ({ x := frame.fr_meter * ((scale * dy) + frame.x0), y := frame.fr_meter * ((scale * north) + frame.y0), z := frame.vfr_meter * (coord.z + frame.z0), t := coord.t } : (Gen.engine.Coord α))

@[nospecialize] def Gen.projections.nsper.Perspective.input_kind {α : Type} [Num α] (self : (Gen.projections.nsper.Perspective α)) : Gen.engine.IoKind :=
  Gen.engine.IoKind.Angular

@[nospecialize] def Gen.projections.nsper.Perspective.meet {α : Type} [Num α] (self : (Gen.projections.nsper.Perspective α)) (eye : (Array α)) (ray : (Array α)) (height : α) (under : α) (over : α) : α := Id.run do
  let CLOSE : α := (1.0e-7 : α)
  let length := Num.sqrt ((Gen.projections.nsper.dot (α := α)) ray ray)
  let (under'1, over'2, along) := (under, over, under)
  let mut under'1 := under'1
  let mut over'2 := over'2
  let mut along := along
  for round in Rs.rangeI (0 : Int) (100 : Int) do
    let at' := (Gen.projections.nsper.point (α := α)) eye ray along
    let (lam, phi, found) := (Gen.engine.cartesian_to_geodetic (α := α)) self.frame.earth (Rs.idx at' (0 : Int)) (Rs.idx at' (1 : Int)) (Rs.idx at' (2 : Int))
    if found > height then
      over'2 := along
    else
      under'1 := along
    if ((Num.abs (found - height)) < CLOSE) ∨ (((Num.abs (over'2 - under'1)) * length) < CLOSE) then
      return along
    let next := along - ((found - height) / ((Gen.projections.nsper.dot (α := α)) ((Gen.projections.nsper.vertical (α := α)) lam phi) ray))
    along := if (round < (10 : Int)) ∧ (((next - under'1) * (next - over'2)) < (0.0 : α)) then next else ((0.5 : α) * (under'1 + over'2))
  return along

@[nospecialize] def Gen.projections.nsper.Perspective.inverse {α : Type} [Num α] (self : (Gen.projections.nsper.Perspective α)) (coord : (Gen.engine.Coord α)) : (Except Gen.engine.TransformError (Gen.engine.Coord α)) := do
  let frame := self.frame
  let height := (frame.vto_meter * coord.z) - frame.z0
  let plane := Gen.projections.nsper.Perspective.geocentric (α := α) self #[(frame.to_meter * coord.x) - frame.x0, (frame.to_meter * coord.y) - frame.y0, (0.0 : α)]
  let eye := Gen.projections.nsper.Perspective.viewpoint (α := α) self
  let ray := #[(Rs.idx plane (0 : Int)) - (Rs.idx eye (0 : Int)), (Rs.idx plane (1 : Int)) - (Rs.idx eye (1 : Int)), (Rs.idx plane (2 : Int)) - (Rs.idx eye (2 : Int))]
  let (a, b) := ((Gen.ellipsoid.Ellipsoid.a' (α := α) frame.earth) + height, (Gen.ellipsoid.Ellipsoid.b (α := α) frame.earth) + height)
  let shape := #[(1.0 : α) / a, (1.0 : α) / a, (1.0 : α) / b]
  let scaled := fun (v : (Array α)) => #[(Rs.idx v (0 : Int)) * (Rs.idx shape (0 : Int)), (Rs.idx v (1 : Int)) * (Rs.idx shape (1 : Int)), (Rs.idx v (2 : Int)) * (Rs.idx shape (2 : Int))]
  let (e, r) := (scaled eye, scaled ray)
  let (qa, qb, qc) := ((Gen.projections.nsper.dot (α := α)) r r, (Gen.projections.nsper.dot (α := α)) e r, ((Gen.projections.nsper.dot (α := α)) e e) - (1.0 : α))
  let root := (qb * qb) - (qa * qc)
  if ¬ (root ≥ (0.0 : α)) then
    throw Gen.engine.TransformError.OutsideDomain
  let (under, over) := if height < self.eye_height then (((-qb) - (Num.sqrt root)) / qa, (0.0 : α)) else (let reach := (Num.sqrt ((Gen.projections.nsper.dot (α := α)) eye eye)) + a; (((-qb) + (Num.sqrt root)) / qa, reach / (Num.sqrt ((Gen.projections.nsper.dot (α := α)) ray ray))))
  let at' := (Gen.projections.nsper.point (α := α)) eye ray (Gen.projections.nsper.Perspective.meet (α := α) self eye ray height under over)
  let (lam, phi, _) := (Gen.engine.cartesian_to_geodetic (α := α)) frame.earth (Rs.idx at' (0 : Int)) (Rs.idx at' (1 : Int)) (Rs.idx at' (2 : Int))
  if ¬ ((Gen.projections.nsper.Perspective.sees (α := α) self at' ((Gen.projections.nsper.vertical (α := α)) lam phi)) = true) then
    throw Gen.engine.TransformError.OutsideDomain
  let (lam'1, phi'2) := (Gen.engine.finish_angular (α := α)) frame lam phi
  return ({ x := lam'1, y := phi'2, z := height, t := coord.t } : (Gen.engine.Coord α))

@[nospecialize] def Gen.projections.nsper.Perspective.output_kind {α : Type} [Num α] (self : (Gen.projections.nsper.Perspective α)) : Gen.engine.IoKind :=
  Gen.engine.IoKind.Projected

@[nospecialize] def Gen.projections.nsper.NsPer.forward {α : Type} [Num α] (self : (Gen.projections.nsper.NsPer α)) (lam : α) (phi : α) : (Except Gen.engine.TransformError (α × α)) := do
  let sinphi := Num.sin phi
  let cosphi := Num.cos phi
  let mut coslam := Num.cos lam
  let mut y := match self.mode with | Gen.projections.nsper.Mode.Oblique => (self.sinph0 * sinphi) + ((self.cosph0 * cosphi) * coslam) | Gen.projections.nsper.Mode.Equator => cosphi * coslam | Gen.projections.nsper.Mode.South => -sinphi | Gen.projections.nsper.Mode.North => sinphi
  if y < self.rp then
    throw Gen.engine.TransformError.OutsideDomain
  y := self.pn1 / (self.p - y)
  let mut x := (y * cosphi) * (Num.sin lam)
  let mut t'1 : α := default
  match self.mode with
  | Gen.projections.nsper.Mode.Oblique =>
    t'1 := y * ((self.cosph0 * sinphi) - ((self.sinph0 * cosphi) * coslam))
  | Gen.projections.nsper.Mode.Equator =>
    t'1 := y * sinphi
  | Gen.projections.nsper.Mode.North =>
    coslam := -coslam
    t'1 := (y * cosphi) * coslam
  | Gen.projections.nsper.Mode.South =>
    t'1 := (y * cosphi) * coslam
  y := t'1
  if self.tilt = true then
    let yt := (y * self.cg) + (x * self.sg)
    let ba := (1.0 : α) / (((yt * self.sw) * self.h) + self.cw)
    x := (((x * self.cg) - (y * self.sg)) * self.cw) * ba
    y := yt * ba
  return (x, y)

@[nospecialize] def Gen.projections.nsper.NsPer.inverse {α : Type} [Num α] (self : (Gen.projections.nsper.NsPer α)) (x : α) (y : α) : (Except Gen.engine.TransformError (α × α)) := do
  let mut x := x
  let mut y := y
  if self.tilt = true then
    let yt := (1.0 : α) / (self.pn1 - (y * self.sw))
    let bm := (self.pn1 * x) * yt
    let bq := ((self.pn1 * y) * self.cw) * yt
    x := (bm * self.cg) + (bq * self.sg)
    y := (bq * self.cg) - (bm * self.sg)
  let rh := Num.hypot x y
  if (Num.abs rh) ≤ (Gen.projections.nsper.EPS10 (α := α) : α) then
    return ((0.0 : α), self.phi0)
  let sinz := (1.0 : α) - ((rh * rh) * self.pfact)
  if sinz < (0.0 : α) then
    throw Gen.engine.TransformError.OutsideDomain
  let sinz'1 := (self.p - (Num.sqrt sinz)) / ((self.pn1 / rh) + (rh / self.pn1))
  let cosz := Num.sqrt ((1.0 : α) - (sinz'1 * sinz'1))
  let mut t'2 : α := default
  match self.mode with
  | Gen.projections.nsper.Mode.Oblique =>
    let phi := Num.asin ((cosz * self.sinph0) + (((y * sinz'1) * self.cosph0) / rh))
    y := (cosz - (self.sinph0 * (Num.sin phi))) * rh
    x := x * (sinz'1 * self.cosph0)
    t'2 := phi
  | Gen.projections.nsper.Mode.Equator =>
    let phi := Num.asin ((y * sinz'1) / rh)
    y := cosz * rh
    x := x * sinz'1
    t'2 := phi
  | Gen.projections.nsper.Mode.North =>
    y := -y
    t'2 := Num.asin cosz
  | Gen.projections.nsper.Mode.South =>
    t'2 := -(Num.asin cosz)
  let phi := t'2
  return (Num.atan2 x y, phi)

end ProjModel
