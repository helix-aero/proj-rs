-- Written by formal/extract from src/projections/affine.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.angle
import ProjModel.Gen.ellipsoid
import ProjModel.Gen.engine.s00
import ProjModel.Gen.projections.affine.s00

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

structure Gen.projections.affine.Affine (α : Type) where
  off : (Gen.projections.affine.Offsets α)
  forward : (Gen.projections.affine.Coeffs α)
  reverse : (Option (Gen.projections.affine.Coeffs α))
  frame : (Gen.engine.Frame α)
  angular : Bool
deriving Inhabited

@[nospecialize] def Gen.projections.affine.Affine.distance_ellipsoid {α : Type} [Num α] (self : (Gen.projections.affine.Affine α)) : (α × α) :=
  (Gen.ellipsoid.Ellipsoid.a' (α := α) self.frame.earth, Gen.ellipsoid.Ellipsoid.es' (α := α) self.frame.earth)

@[nospecialize] def Gen.projections.affine.apply_forward {α : Type} [Num α] (coeffs : (Gen.projections.affine.Coeffs α)) (off : (Gen.projections.affine.Offsets α)) (coord : (Gen.engine.Coord α)) : (Gen.engine.Coord α) :=
  ({ x := ((off.x + (coeffs.s11 * coord.x)) + (coeffs.s12 * coord.y)) + (coeffs.s13 * coord.z), y := ((off.y + (coeffs.s21 * coord.x)) + (coeffs.s22 * coord.y)) + (coeffs.s23 * coord.z), z := ((off.z + (coeffs.s31 * coord.x)) + (coeffs.s32 * coord.y)) + (coeffs.s33 * coord.z), t := off.t + (coeffs.tscale * coord.t) } : (Gen.engine.Coord α))

@[nospecialize] def Gen.projections.affine.Affine.forward_raw {α : Type} [Num α] (self : (Gen.projections.affine.Affine α)) (coord : (Gen.engine.Coord α)) : (Gen.engine.Coord α) :=
  (Gen.projections.affine.apply_forward (α := α)) self.forward self.off coord

@[nospecialize] def Gen.projections.affine.Affine.forward_angular {α : Type} [Num α] (self : (Gen.projections.affine.Affine α)) (coord : (Gen.engine.Coord α)) : (Except Gen.engine.TransformError (Gen.engine.Coord α)) := do
  let t'1 ← (Gen.engine.prepare_forward (α := α)) self.frame coord.x coord.y
  let (lam, phi) := t'1
  let shifted := Gen.projections.affine.Affine.forward_raw (α := α) self ({ x := lam, y := phi, z := coord.z, t := coord.t } : (Gen.engine.Coord α))
  return ({ x := (Gen.engine.wrap_longitude (α := α)) self.frame.lon_wrap shifted.x, y := shifted.y, z := self.frame.vfr_meter * (shifted.z + self.frame.z0), t := shifted.t } : (Gen.engine.Coord α))

@[nospecialize] def Gen.projections.affine.Affine.forward' {α : Type} [Num α] (self : (Gen.projections.affine.Affine α)) (coord : (Gen.engine.Coord α)) : (Except Gen.engine.TransformError (Gen.engine.Coord α)) :=
  if self.angular = true then (Gen.projections.affine.Affine.forward_angular (α := α) self coord) else (.ok (Gen.projections.affine.Affine.forward_raw (α := α) self coord))

@[nospecialize] def Gen.projections.affine.Affine.input_kind {α : Type} [Num α] (self : (Gen.projections.affine.Affine α)) : Gen.engine.IoKind :=
  if self.angular = true then Gen.engine.IoKind.Angular else Gen.engine.IoKind.Any

@[nospecialize] def Gen.projections.affine.apply_reverse {α : Type} [Num α] (coeffs : (Gen.projections.affine.Coeffs α)) (off : (Gen.projections.affine.Offsets α)) (coord : (Gen.engine.Coord α)) : (Gen.engine.Coord α) :=
  (let x := coord.x - off.x; let y := coord.y - off.y; let z := coord.z - off.z; ({ x := ((coeffs.s11 * x) + (coeffs.s12 * y)) + (coeffs.s13 * z), y := ((coeffs.s21 * x) + (coeffs.s22 * y)) + (coeffs.s23 * z), z := ((coeffs.s31 * x) + (coeffs.s32 * y)) + (coeffs.s33 * z), t := coeffs.tscale * (coord.t - off.t) } : (Gen.engine.Coord α)))

@[nospecialize] def Gen.projections.affine.Affine.inverse_raw {α : Type} [Num α] (self : (Gen.projections.affine.Affine α)) (coord : (Gen.engine.Coord α)) : (Except Gen.engine.TransformError (Gen.engine.Coord α)) := do
  let some reverse := self.reverse
    | throw Gen.engine.TransformError.NoInverse
  return (Gen.projections.affine.apply_reverse (α := α)) reverse self.off coord

@[nospecialize] def Gen.projections.affine.finish_angular {α : Type} [Num α] (frame : (Gen.engine.Frame α)) (lam : α) (phi : α) : (α × α) := Id.run do
  let mut lam := lam
  let mut phi := phi
  lam := (lam + frame.from_greenwich) + frame.lam0
  if ¬ (frame.over = true) then
    lam := (Gen.angle.adjlon (α := α)) lam
  if frame.geoc = true then
    phi := (Gen.engine.geographic_to_geocentric (α := α)) phi frame.factor_one_es
  return (lam, phi)

@[nospecialize] def Gen.projections.affine.Affine.inverse_angular {α : Type} [Num α] (self : (Gen.projections.affine.Affine α)) (coord : (Gen.engine.Coord α)) : (Except Gen.engine.TransformError (Gen.engine.Coord α)) := do
  let z := (self.frame.vto_meter * coord.z) - self.frame.z0
  let t'1 ← Gen.projections.affine.Affine.inverse_raw (α := α) self ({ x := coord.x, y := coord.y, z := z, t := coord.t } : (Gen.engine.Coord α))
  let shifted := t'1
  let (lam, phi) := (Gen.projections.affine.finish_angular (α := α)) self.frame shifted.x shifted.y
  return ({ x := lam, y := phi, z := shifted.z, t := shifted.t } : (Gen.engine.Coord α))

@[nospecialize] def Gen.projections.affine.Affine.inverse {α : Type} [Num α] (self : (Gen.projections.affine.Affine α)) (coord : (Gen.engine.Coord α)) : (Except Gen.engine.TransformError (Gen.engine.Coord α)) :=
  if self.angular = true then (Gen.projections.affine.Affine.inverse_angular (α := α) self coord) else (Gen.projections.affine.Affine.inverse_raw (α := α) self coord)

@[nospecialize] def Gen.projections.affine.Affine.output_kind {α : Type} [Num α] (self : (Gen.projections.affine.Affine α)) : Gen.engine.IoKind :=
  if self.angular = true then Gen.engine.IoKind.Angular else Gen.engine.IoKind.Any

structure Gen.projections.affine.VertOffset (α : Type) where
  frame : (Gen.engine.Frame α)
  slope_lon : α
  slope_lat : α
  zoff : α
  rho0 : α
  nu0 : α
deriving Inhabited

@[nospecialize] def Gen.projections.affine.VertOffset.distance_ellipsoid {α : Type} [Num α] (self : (Gen.projections.affine.VertOffset α)) : (α × α) :=
  (Gen.ellipsoid.Ellipsoid.a' (α := α) self.frame.earth, Gen.ellipsoid.Ellipsoid.es' (α := α) self.frame.earth)

@[nospecialize] def Gen.projections.affine.VertOffset.offset {α : Type} [Num α] (self : (Gen.projections.affine.VertOffset α)) (phi : α) (lam : α) : α :=
  (let lam'1 := if (self.frame.lon_wrap.isSome = true) ∨ (¬ (self.frame.over = true)) then ((Gen.projections.affine.one_name (α := α)) ((Gen.angle.adjlon (α := α)) lam)) else lam; (self.zoff + ((self.slope_lat * self.rho0) * (phi - self.frame.phi0))) + (((self.slope_lon * self.nu0) * lam'1) * (Num.cos phi)))

@[nospecialize] def Gen.projections.affine.VertOffset.forward {α : Type} [Num α] (self : (Gen.projections.affine.VertOffset α)) (coord : (Gen.engine.Coord α)) : (Except Gen.engine.TransformError (Gen.engine.Coord α)) := do
  let t'1 ← (Gen.engine.prepare_forward (α := α)) self.frame coord.x coord.y
  let (lam, phi) := t'1
  let z := coord.z + (Gen.projections.affine.VertOffset.offset (α := α) self phi lam)
  return ({ x := (Gen.engine.wrap_longitude (α := α)) self.frame.lon_wrap (lam + self.frame.lam0), y := phi, z := self.frame.vfr_meter * (z + self.frame.z0), t := coord.t } : (Gen.engine.Coord α))

@[nospecialize] def Gen.projections.affine.VertOffset.input_kind {α : Type} [Num α] (self : (Gen.projections.affine.VertOffset α)) : Gen.engine.IoKind :=
  Gen.engine.IoKind.Angular

@[nospecialize] def Gen.projections.affine.VertOffset.inverse {α : Type} [Num α] (self : (Gen.projections.affine.VertOffset α)) (coord : (Gen.engine.Coord α)) : (Except Gen.engine.TransformError (Gen.engine.Coord α)) := do
  let z := (self.frame.vto_meter * coord.z) - self.frame.z0
  let mut lam := coord.x - self.frame.lam0
  if ¬ (self.frame.over = true) then
    lam := (Gen.angle.adjlon (α := α)) lam
  let phi := coord.y
  let z'1 := z - (Gen.projections.affine.VertOffset.offset (α := α) self phi lam)
  let (lam'2, phi'3) := (Gen.projections.affine.finish_angular (α := α)) self.frame lam phi
  return ({ x := lam'2, y := phi'3, z := z'1, t := coord.t } : (Gen.engine.Coord α))

@[nospecialize] def Gen.projections.affine.VertOffset.output_kind {α : Type} [Num α] (self : (Gen.projections.affine.VertOffset α)) : Gen.engine.IoKind :=
  Gen.engine.IoKind.Angular

@[nospecialize] def Gen.projections.affine.term {α : Type} [Num α] (params : Gen.engine.Params) (key : String) : (Except Gen.engine.CreateError α) := do
  let t'1 ← Gen.engine.Params.number (α := α) params key
  return t'1.getD (0.0 : α)

@[nospecialize] def Gen.projections.affine.diagonal {α : Type} [Num α] (params : Gen.engine.Params) (key : String) (default' : α) : (Except Gen.engine.CreateError α) :=
  if (Gen.engine.Params.flag (α := α) params key) = true then ((Gen.projections.affine.term (α := α)) params key) else (.ok default')

@[nospecialize] def Gen.projections.affine.affine_from {α : Type} [Num α] (params : Gen.engine.Params) (frame : (Gen.engine.Frame α)) : (Except Gen.engine.CreateError (Gen.projections.affine.Affine α)) := do
  let mut forward := Gen.projections.affine.Coeffs.identity (α := α)
  let t'1 ← (Gen.projections.affine.diagonal (α := α)) params "s11" forward.s11
  forward := ({ forward with s11 := t'1 } : (Gen.projections.affine.Coeffs α))
  let t'2 ← (Gen.projections.affine.term (α := α)) params "s12"
  forward := ({ forward with s12 := t'2 } : (Gen.projections.affine.Coeffs α))
  let t'3 ← (Gen.projections.affine.term (α := α)) params "s13"
  forward := ({ forward with s13 := t'3 } : (Gen.projections.affine.Coeffs α))
  let t'4 ← (Gen.projections.affine.term (α := α)) params "s21"
  forward := ({ forward with s21 := t'4 } : (Gen.projections.affine.Coeffs α))
  let t'5 ← (Gen.projections.affine.diagonal (α := α)) params "s22" forward.s22
  forward := ({ forward with s22 := t'5 } : (Gen.projections.affine.Coeffs α))
  let t'6 ← (Gen.projections.affine.term (α := α)) params "s23"
  forward := ({ forward with s23 := t'6 } : (Gen.projections.affine.Coeffs α))
  let t'7 ← (Gen.projections.affine.term (α := α)) params "s31"
  forward := ({ forward with s31 := t'7 } : (Gen.projections.affine.Coeffs α))
  let t'8 ← (Gen.projections.affine.term (α := α)) params "s32"
  forward := ({ forward with s32 := t'8 } : (Gen.projections.affine.Coeffs α))
  let t'9 ← (Gen.projections.affine.diagonal (α := α)) params "s33" forward.s33
  forward := ({ forward with s33 := t'9 } : (Gen.projections.affine.Coeffs α))
  let t'10 ← (Gen.projections.affine.diagonal (α := α)) params "tscale" forward.tscale
  forward := ({ forward with tscale := t'10 } : (Gen.projections.affine.Coeffs α))
  let reverse := (Gen.projections.affine.inverse_coeffs (α := α)) forward
  let t'11 ← (Gen.projections.affine.term (α := α)) params "xoff"
  let t'12 ← (Gen.projections.affine.term (α := α)) params "yoff"
  let t'13 ← (Gen.projections.affine.term (α := α)) params "zoff"
  let t'14 ← (Gen.projections.affine.term (α := α)) params "toff"
  return ({ off := ({ x := t'11, y := t'12, z := t'13, t := t'14 } : (Gen.projections.affine.Offsets α)), forward := forward, reverse := reverse, frame := frame, angular := false } : (Gen.projections.affine.Affine α))

@[nospecialize] def Gen.projections.affine.geogoffset_from {α : Type} [Num α] (params : Gen.engine.Params) (frame : (Gen.engine.Frame α)) : (Except Gen.engine.CreateError (Gen.projections.affine.Affine α)) := do
  let t'1 ← (Gen.projections.affine.term (α := α)) params "dlon"
  let t'2 ← (Gen.projections.affine.term (α := α)) params "dlat"
  let t'3 ← (Gen.projections.affine.term (α := α)) params "dh"
  return ({ off := ({ x := t'1 * (Gen.projections.affine.ARCSEC_TO_RAD (α := α) : α), y := t'2 * (Gen.projections.affine.ARCSEC_TO_RAD (α := α) : α), z := t'3, t := (0.0 : α) } : (Gen.projections.affine.Offsets α)), forward := Gen.projections.affine.Coeffs.identity (α := α), reverse := some (Gen.projections.affine.Coeffs.identity (α := α)), frame := frame, angular := true } : (Gen.projections.affine.Affine α))

@[nospecialize] def Gen.projections.affine.vertoffset_from {α : Type} [Num α] (params : Gen.engine.Params) (frame : (Gen.engine.Frame α)) : (Except Gen.engine.CreateError (Gen.projections.affine.VertOffset α)) := do
  let sinlat0 := Num.sin frame.phi0
  let denom := (1.0 : α) - (((Gen.ellipsoid.Ellipsoid.es' (α := α) frame.earth) * sinlat0) * sinlat0)
  let root := Num.sqrt denom
  let t'1 ← (Gen.projections.affine.term (α := α)) params "slope_lon"
  let t'2 ← (Gen.projections.affine.term (α := α)) params "slope_lat"
  let t'3 ← (Gen.projections.affine.term (α := α)) params "dh"
  return ({ frame := frame, slope_lon := t'1 * (Gen.projections.affine.ARCSEC_TO_RAD (α := α) : α), slope_lat := t'2 * (Gen.projections.affine.ARCSEC_TO_RAD (α := α) : α), zoff := t'3, rho0 := ((Gen.ellipsoid.Ellipsoid.a' (α := α) frame.earth) * (Gen.ellipsoid.Ellipsoid.one_es (α := α) frame.earth)) / (denom * root), nu0 := (Gen.ellipsoid.Ellipsoid.a' (α := α) frame.earth) / root } : (Gen.projections.affine.VertOffset α))

end ProjModel
