-- Written by formal/extract from src/projections/datum_ops.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.ellipsoid
import ProjModel.Gen.engine.datum_ops.helmert_batch.s00
import ProjModel.Gen.engine.datum_ops.s00
import ProjModel.Gen.engine.s00
import ProjModel.Gen.gpu.program
import ProjModel.Gen.proj.s00

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.engine.datum_ops.WebMerc.forward {α : Type} [Num α] (self : Gen.engine.datum_ops.WebMerc) (lam : α) (phi : α) : (Except Gen.engine.TransformError (α × α)) := do
  let y := Num.asinh (Num.tan phi)
  if (¬ ((Num.isFinite lam) = true)) ∨ (¬ ((Num.isFinite y) = true)) then
    throw Gen.engine.TransformError.OutsideDomain
  return (lam, y)

@[nospecialize] def Gen.engine.datum_ops.WebMerc.inverse {α : Type} [Num α] (self : Gen.engine.datum_ops.WebMerc) (x : α) (y : α) : (Except Gen.engine.TransformError (α × α)) := do
  let phi := Num.atan (Num.sinh y)
  if (¬ ((Num.isFinite x) = true)) ∨ (¬ ((Num.isFinite phi) = true)) then
    throw Gen.engine.TransformError.OutsideDomain
  return (x, phi)

@[nospecialize] def Gen.engine.datum_ops.WebMerc.toKernel {α : Type} [Num α] (self : Gen.engine.datum_ops.WebMerc) : (Gen.engine.Kernel α) :=
  let base : (Gen.engine.Kernel α) := { (default : (Gen.engine.Kernel α)) with forward := Gen.engine.datum_ops.WebMerc.forward (α := α) self, inverse := Gen.engine.datum_ops.WebMerc.inverse (α := α) self }
  base

structure Gen.engine.datum_ops.EpochShift (α : Type) where
  frame : (Gen.engine.Frame α)
  tx : α
  ty : α
  tz : α
  dtx : α
  dty : α
  dtz : α
  t_epoch : α
  law : (Gen.engine.datum_ops.Law α)
  fixed : (Option (Gen.engine.datum_ops.helmert_batch.Fixed α))
deriving Inhabited

@[nospecialize] def Gen.engine.datum_ops.EpochShift.distance_ellipsoid {α : Type} [Num α] (self : (Gen.engine.datum_ops.EpochShift α)) : (α × α) :=
  (Gen.ellipsoid.Ellipsoid.a' (α := α) self.frame.earth, Gen.ellipsoid.Ellipsoid.es' (α := α) self.frame.earth)

@[nospecialize] def Gen.engine.datum_ops.EpochShift.observed_dt {α : Type} [Num α] (self : (Gen.engine.datum_ops.EpochShift α)) (t : α) : α :=
  (let observed := if (Num.isFinite t) = true then t else self.t_epoch; observed - self.t_epoch)

@[nospecialize] def Gen.engine.datum_ops.EpochShift.apply {α : Type} [Num α] (self : (Gen.engine.datum_ops.EpochShift α)) (coord : (Gen.engine.Coord α)) (sense : Gen.engine.datum_ops.Sense) : (Gen.engine.Coord α) :=
  (let dt := Gen.engine.datum_ops.EpochShift.observed_dt (α := α) self coord.t; let (x, y, z) := match self.law with | Gen.engine.datum_ops.Law.Planar scale dscale theta dtheta => (let now := ({ tx := self.tx, ty := self.ty, scale := scale + (dscale * dt), theta := theta + (dtheta * dt) } : (Gen.engine.datum_ops.PlanarNow α)); match sense with | Gen.engine.datum_ops.Sense.Forward => (let (x, y, z) := (Gen.engine.datum_ops.planar_kernel (α := α)) now coord.x coord.y coord.z sense; let frame := self.frame; (frame.fr_meter * (x + frame.x0), frame.fr_meter * (y + frame.y0), frame.vfr_meter * (z + frame.z0))) | Gen.engine.datum_ops.Sense.Inverse => (let frame := self.frame; (Gen.engine.datum_ops.planar_kernel (α := α)) now ((frame.to_meter * coord.x) - frame.x0) ((frame.to_meter * coord.y) - frame.y0) ((frame.vto_meter * coord.z) - frame.z0) sense)) | Gen.engine.datum_ops.Law.Spatial angles convention ppm dppm rx ry rz drx dry drz px py pz => (let now := ({ tx := self.tx + (self.dtx * dt), ty := self.ty + (self.dty * dt), tz := self.tz + (self.dtz * dt), ppm := ppm + (dppm * dt), rx := rx + (drx * dt), ry := ry + (dry * dt), rz := rz + (drz * dt), px := px, py := py, pz := pz, angles := angles, convention := convention } : (Gen.engine.datum_ops.SpatialNow α)); let meter := match sense with | Gen.engine.datum_ops.Sense.Forward => (1.0 : α) | Gen.engine.datum_ops.Sense.Inverse => self.frame.to_meter; let (x, y, z) := (Gen.engine.datum_ops.spatial_kernel (α := α)) now (meter * coord.x) (meter * coord.y) (meter * coord.z) sense; match sense with | Gen.engine.datum_ops.Sense.Forward => (let out := self.frame.fr_meter; (out * x, out * y, out * z)) | Gen.engine.datum_ops.Sense.Inverse => (x, y, z)); ({ x := x, y := y, z := z, t := coord.t } : (Gen.engine.Coord α)))

@[nospecialize] def Gen.engine.datum_ops.EpochShift.forward {α : Type} [Num α] (self : (Gen.engine.datum_ops.EpochShift α)) (coord : (Gen.engine.Coord α)) : (Except Gen.engine.TransformError (Gen.engine.Coord α)) :=
  .ok (Gen.engine.datum_ops.EpochShift.apply (α := α) self coord Gen.engine.datum_ops.Sense.Forward)

@[nospecialize] def Gen.engine.datum_ops.EpochShift.input_kind {α : Type} [Num α] (self : (Gen.engine.datum_ops.EpochShift α)) : Gen.engine.IoKind :=
  match self.law with | Gen.engine.datum_ops.Law.Planar _ _ _ _ => Gen.engine.IoKind.Projected | Gen.engine.datum_ops.Law.Spatial _ _ _ _ _ _ _ _ _ _ _ _ _ => Gen.engine.IoKind.Cartesian

@[nospecialize] def Gen.engine.datum_ops.EpochShift.inverse {α : Type} [Num α] (self : (Gen.engine.datum_ops.EpochShift α)) (coord : (Gen.engine.Coord α)) : (Except Gen.engine.TransformError (Gen.engine.Coord α)) :=
  .ok (Gen.engine.datum_ops.EpochShift.apply (α := α) self coord Gen.engine.datum_ops.Sense.Inverse)

@[nospecialize] def Gen.engine.datum_ops.EpochShift.output_kind {α : Type} [Num α] (self : (Gen.engine.datum_ops.EpochShift α)) : Gen.engine.IoKind :=
  Gen.engine.datum_ops.EpochShift.input_kind (α := α) self

@[nospecialize] def Gen.engine.datum_ops.invalid_convention {α : Type} [Num α] : Gen.engine.CreateError :=
  (Gen.engine.CreateError.illegal (α := α)) "helmert: invalid value for 'convention' argument"

@[nospecialize] def Gen.engine.datum_ops.convention_of {α : Type} [Num α] (params : Gen.engine.Params) (helmert_towgs84 : Bool) : (Except Gen.engine.CreateError Gen.engine.datum_ops.Convention) := do
  let mut t'1 : Gen.engine.datum_ops.Convention := default
  let t'2 := Gen.engine.Params.text (α := α) params "convention"
  match t'2 with
  | none =>
    if ((Gen.engine.Params.flag (α := α) params "convention") = true) then
      throw (Gen.engine.datum_ops.invalid_convention (α := α))
    else
      match t'2 with
      | none =>
        throw ((Gen.engine.CreateError.missing (α := α)) "helmert: missing 'convention' argument")
      | some "position_vector" =>
        t'1 := Gen.engine.datum_ops.Convention.PositionVector
      | some "coordinate_frame" =>
        t'1 := Gen.engine.datum_ops.Convention.CoordinateFrame
      | some _ =>
        throw (Gen.engine.datum_ops.invalid_convention (α := α))
      | _ =>
        throw default
  | _ =>
    match t'2 with
    | none =>
      throw ((Gen.engine.CreateError.missing (α := α)) "helmert: missing 'convention' argument")
    | some "position_vector" =>
      t'1 := Gen.engine.datum_ops.Convention.PositionVector
    | some "coordinate_frame" =>
      t'1 := Gen.engine.datum_ops.Convention.CoordinateFrame
    | some _ =>
      throw (Gen.engine.datum_ops.invalid_convention (α := α))
    | _ =>
      throw default
  let convention := t'1
  if ((helmert_towgs84 = true) ∧ ((Gen.engine.Params.flag (α := α) params "towgs84") = true)) ∧ ((match convention with | Gen.engine.datum_ops.Convention.CoordinateFrame => true | _ => false) = true) then
    throw ((Gen.engine.CreateError.illegal (α := α)) "helmert: towgs84 should only be used with convention=position_vector")
  return convention

@[nospecialize] def Gen.engine.datum_ops.optional_number {α : Type} [Num α] (params : Gen.engine.Params) (key : String) : (Except Gen.engine.CreateError α) := do
  if ¬ ((Gen.engine.Params.flag (α := α) params key) = true) then
    return (0.0 : α)
  let t'1 ← Gen.engine.Params.number (α := α) params key
  let value := t'1.getD (0.0 : α)
  if ¬ ((Num.isFinite value) = true) then
    throw (Gen.engine.CreateError.IllegalValue ((Gen.engine.datum_ops.key_name (α := α)) key))
  return value

@[nospecialize] def Gen.engine.datum_ops.switch {α : Type} [Num α] (params : Gen.engine.Params) (key : String) : (Except Gen.engine.CreateError (Option Gen.engine.datum_ops.Switch)) := do
  if ¬ ((Gen.engine.Params.flag (α := α) params key) = true) then
    return none
  let some text := Gen.engine.Params.text (α := α) params key
    | return some Gen.engine.datum_ops.Switch.On
  match Rs.getO (Rs.bytes text) 0 with
  | none | some 84 | some 116 =>
    return some Gen.engine.datum_ops.Switch.On
  | some 70 | some 102 =>
    return some Gen.engine.datum_ops.Switch.Off
  | _ =>
    throw (Gen.engine.CreateError.IllegalValue ((Gen.engine.datum_ops.key_name (α := α)) key))

@[nospecialize] def Gen.engine.datum_ops.towgs84_values {α : Type} [Num α] (text : String) : (Except Gen.engine.CreateError (Array α)) := do
  let mut values := Array.replicate (Int.toNat (7 : Int)) (0.0 : α)
  if text.isEmpty = true then
    return values
  for (index, piece) in (Rs.split text (Rs.pChar ',')).mapIdx fun k x => ((k : Int), x) do
    if index ≥ (7 : Int) then
      break
    let piece'1 := Rs.trim piece
    if piece'1.isEmpty = true then
      continue
    let some value := (Gen.engine.proj_number (α := α)) piece'1
      | throw (Gen.engine.CreateError.IllegalValue "towgs84")
    if (¬ ((Num.isFinite value) = true)) ∨ ((Rs.contains piece'1 (Rs.pChar '_')) = true) then
      throw (Gen.engine.CreateError.IllegalValue "towgs84")
    values := Rs.setIdx values index value
  return values

structure Gen.engine.datum_ops.Molodensky (α : Type) where
  frame : (Gen.engine.Frame α)
  dx : α
  dy : α
  dz : α
  da : α
  df : α
  form : Gen.engine.datum_ops.MolodenskyForm
deriving Inhabited

@[nospecialize] def Gen.engine.datum_ops.Molodensky.distance_ellipsoid {α : Type} [Num α] (self : (Gen.engine.datum_ops.Molodensky α)) : (α × α) :=
  (Gen.ellipsoid.Ellipsoid.a' (α := α) self.frame.earth, Gen.ellipsoid.Ellipsoid.es' (α := α) self.frame.earth)

@[nospecialize] def Gen.engine.datum_ops.Molodensky.longitude_shift {α : Type} [Num α] (self : (Gen.engine.datum_ops.Molodensky α)) (slam : α) (clam : α) (axis_distance : α) : (Except Gen.engine.TransformError α) := do
  let shift := Num.hypot self.dx self.dy
  if Num.eq shift (0.0 : α) then
    return (0.0 : α)
  if (Num.abs axis_distance) ≤ shift then
    throw Gen.engine.TransformError.OutsideDomain
  return (((-self.dx) * slam) + (self.dy * clam)) / axis_distance

@[nospecialize] def Gen.engine.datum_ops.Molodensky.deltas {α : Type} [Num α] (self : (Gen.engine.datum_ops.Molodensky α)) (lam : α) (phi : α) (height : α) : (Except Gen.engine.TransformError (α × α × α)) := do
  let earth := self.frame.earth
  let a := Gen.ellipsoid.Ellipsoid.a' (α := α) earth
  let f := Gen.ellipsoid.Ellipsoid.flattening (α := α) earth
  let es := Gen.ellipsoid.Ellipsoid.es' (α := α) earth
  let slam := Num.sin lam
  let clam := Num.cos lam
  let sphi := Num.sin phi
  let cphi := Num.cos phi
  let mut t'1 : (α × α × α) := default
  match self.form with
  | Gen.engine.datum_ops.MolodenskyForm.Standard =>
    let rho := (Gen.engine.datum_ops.meridian (α := α)) a es phi
    let nu := (Gen.engine.datum_ops.prime_vertical (α := α)) a es phi
    let mut dphi := ((((((-self.dx) * sphi) * clam) - ((self.dy * sphi) * slam)) + (self.dz * cphi)) + (((((nu * es) * sphi) * cphi) * self.da) / a)) + (((sphi * cphi) * ((rho / ((1.0 : α) - f)) + (nu * ((1.0 : α) - f)))) * self.df)
    let dphi_denom := rho + height
    if Num.eq dphi_denom (0.0 : α) then
      throw Gen.engine.TransformError.OutsideDomain
    dphi := dphi / dphi_denom
    let t'3 ← Gen.engine.datum_ops.Molodensky.longitude_shift (α := α) self slam clam ((nu + height) * cphi)
    let dlam := t'3
    let dh := (((((self.dx * cphi) * clam) + ((self.dy * cphi) * slam)) + (self.dz * sphi)) - ((a / nu) * self.da)) + ((((nu * ((1.0 : α) - f)) * sphi) * sphi) * self.df)
    t'1 := (dphi, dlam, dh)
  | Gen.engine.datum_ops.MolodenskyForm.Abridged =>
    let adffda := (a * self.df) + (f * self.da)
    let dphi := ((((((-self.dx) * sphi) * clam) - ((self.dy * sphi) * slam)) + (self.dz * cphi)) + (adffda * (Num.sin ((2.0 : α) * phi)))) / ((Gen.engine.datum_ops.meridian (α := α)) a es phi)
    let t'5 ← Gen.engine.datum_ops.Molodensky.longitude_shift (α := α) self slam clam (((Gen.engine.datum_ops.prime_vertical (α := α)) a es phi) * cphi)
    let dlam := t'5
    let dh := (((((self.dx * cphi) * clam) + ((self.dy * cphi) * slam)) + (self.dz * sphi)) - self.da) + ((adffda * sphi) * sphi)
    t'1 := (dphi, dlam, dh)
  let (dphi, dlam, dh) := t'1
  return (dlam, dphi, dh)

@[nospecialize] def Gen.engine.datum_ops.Molodensky.forward {α : Type} [Num α] (self : (Gen.engine.datum_ops.Molodensky α)) (coord : (Gen.engine.Coord α)) : (Except Gen.engine.TransformError (Gen.engine.Coord α)) := do
  if ((Num.isNan coord.x) = true) ∨ ((Num.isNan coord.y) = true) then
    return ({ x := (Num.nan : α), y := (Num.nan : α), z := coord.z, t := coord.t } : (Gen.engine.Coord α))
  let t'1 ← (Gen.engine.prepare_forward (α := α)) self.frame coord.x coord.y
  let (lam, phi) := t'1
  let t'2 ← Gen.engine.datum_ops.Molodensky.deltas (α := α) self lam phi coord.z
  let (dlam, dphi, dh) := t'2
  return ({ x := (Gen.engine.wrap_longitude (α := α)) self.frame.lon_wrap (lam + dlam), y := phi + dphi, z := self.frame.vfr_meter * ((coord.z + dh) + self.frame.z0), t := coord.t } : (Gen.engine.Coord α))

@[nospecialize] def Gen.engine.datum_ops.Molodensky.input_kind {α : Type} [Num α] (self : (Gen.engine.datum_ops.Molodensky α)) : Gen.engine.IoKind :=
  Gen.engine.IoKind.Angular

@[nospecialize] def Gen.engine.datum_ops.Molodensky.inverse {α : Type} [Num α] (self : (Gen.engine.datum_ops.Molodensky α)) (coord : (Gen.engine.Coord α)) : (Except Gen.engine.TransformError (Gen.engine.Coord α)) := do
  if ((Num.isNan coord.x) = true) ∨ ((Num.isNan coord.y) = true) then
    return ({ x := (Num.nan : α), y := (Num.nan : α), z := coord.z, t := coord.t } : (Gen.engine.Coord α))
  let height := (self.frame.vto_meter * coord.z) - self.frame.z0
  let t'1 ← Gen.engine.datum_ops.Molodensky.deltas (α := α) self coord.x coord.y height
  let (dlam, dphi, dh) := t'1
  let (lam, phi) := (Gen.engine.finish_angular (α := α)) self.frame (coord.x - dlam) (coord.y - dphi)
  return ({ x := lam, y := phi, z := height - dh, t := coord.t } : (Gen.engine.Coord α))

@[nospecialize] def Gen.engine.datum_ops.Molodensky.output_kind {α : Type} [Num α] (self : (Gen.engine.datum_ops.Molodensky α)) : Gen.engine.IoKind :=
  Gen.engine.IoKind.Angular

@[nospecialize] def Gen.engine.datum_ops.required_number {α : Type} [Num α] (params : Gen.engine.Params) (key : String) : (Except Gen.engine.CreateError α) := do
  if ¬ ((Gen.engine.Params.flag (α := α) params key) = true) then
    throw ((Gen.engine.CreateError.missing (α := α)) ("missing " ++ key))
  (Gen.engine.datum_ops.optional_number (α := α)) params key

@[nospecialize] def Gen.engine.datum_ops.WebMerc.gpu_kernel {α : Type} [Num α] (self : Gen.engine.datum_ops.WebMerc) (way : Gen.proj.Direction) : (Option (Gen.gpu.program.GpuOp α)) :=
  (let code := if way = Gen.proj.Direction.Inverse then Gen.gpu.program.Opcode.MercInv else Gen.gpu.program.Opcode.MercFwd; some ((Gen.gpu.program.GpuOp.new (α := α)) code #[(1.0 : α)]))

end ProjModel
