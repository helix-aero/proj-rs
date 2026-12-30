-- Written by formal/extract from src/engine.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.angle
import ProjModel.Gen.context.s01
import ProjModel.Gen.ellipsoid
import ProjModel.Gen.engine.cart_batch.s01
import ProjModel.Gen.engine.s00
import ProjModel.Gen.engine.s01
import ProjModel.Gen.error
import ProjModel.Gen.gie_api.s00
import ProjModel.Gen.gie_api.s01
import ProjModel.Gen.lcc.s00
import ProjModel.Gen.lcc.s01
import ProjModel.Gen.merc.s00
import ProjModel.Gen.merc.s01
import ProjModel.Gen.network.s00
import ProjModel.Gen.proj.s00
import ProjModel.Gen.projmath
import ProjModel.Gen.tmerc.s00
import ProjModel.Gen.tmerc.s01
import ProjModel.Gen.tmerc_approx.s00
import ProjModel.Gen.tmerc_approx.s01

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

structure Gen.engine.Operation (α : Type) where
  step : (Gen.engine.Step α)
  name : String
  context : Gen.context.Context
  parameters : (Array Gen.engine.ParamUse)
deriving Inhabited

@[nospecialize] def Gen.engine.classic_tmerc {α : Type} [Num α] (frame : (Gen.engine.Frame α)) : (Gen.engine.Step α) :=
  (let kernel := (Gen.tmerc.Tmerc.from_radians (α := α)) frame.earth (0.0 : α) frame.phi0 frame.k0 (0.0 : α) (0.0 : α); let batch := Gen.engine.TmercBatch.mk kernel; Gen.engine.Classic.toStep (α := α) ((Gen.engine.Classic.new (α := α)) frame (Gen.tmerc.Tmerc.toKernel (α := α) kernel)))

@[nospecialize] def Gen.engine.build_etmerc {α : Type} [Num α] (u_params : Gen.engine.Params) (frame : (Gen.engine.Frame α)) : (Except Gen.engine.CreateError (Gen.engine.Step α)) := do
  if Num.eq (Gen.ellipsoid.Ellipsoid.es' (α := α) frame.earth) (0.0 : α) then
    throw ((Gen.engine.CreateError.illegal (α := α)) "Invalid value for eccentricity: it should not be zero")
  return (Gen.engine.classic_tmerc (α := α)) frame

@[nospecialize] def Gen.engine.build_lcc {α : Type} [Num α] (params : Gen.engine.Params) (frame : (Gen.engine.Frame α)) : (Except Gen.engine.CreateError (Gen.engine.Step α)) := do
  let t'1 ← Gen.engine.Params.radians (α := α) params "lat_1"
  let lat1 := t'1.getD (0.0 : α)
  let t'2 ← Gen.engine.Params.radians (α := α) params "lat_2"
  let lat2 := t'2
  let mut t'3 : α := default
  let mut t'4 : Bool := lat2.isNone
  if t'4 then
    let t'5 ← Gen.engine.Params.radians (α := α) params "lat_0"
    t'4 := t'5.isNone
  if t'4 = true then
    t'3 := lat1
  else
    t'3 := frame.phi0
  let phi0 := t'3
  let lat2'6 := lat2.getD lat1
  let EPS10 : α := (1.0e-10 : α)
  if (Num.abs (lat1 + lat2'6)) < EPS10 then
    throw ((Gen.engine.CreateError.illegal (α := α)) "Invalid value for lat_1 and lat_2: |lat_1 + lat_2| should be > 0")
  if ((Num.abs (Num.cos lat1)) < EPS10) ∨ ((Num.abs lat1) ≥ (Rs.fracPi2 : α)) then
    throw ((Gen.engine.CreateError.illegal (α := α)) "Invalid value for lat_1: |lat_1| should be < 90°")
  if ((Num.abs (Num.cos lat2'6)) < EPS10) ∨ ((Num.abs lat2'6) ≥ (Rs.fracPi2 : α)) then
    throw ((Gen.engine.CreateError.illegal (α := α)) "Invalid value for lat_2: |lat_2| should be < 90°")
  let t'7 ← Except.mapError (fun (_ : Gen.error.ProjectionError) => if Num.eq (Gen.ellipsoid.Ellipsoid.es' (α := α) frame.earth) (0.0 : α) then ((Gen.engine.CreateError.illegal (α := α)) "Invalid value for lat_1 and lat_2: |lat_1 + lat_2| should be > 0") else ((Gen.engine.CreateError.illegal (α := α)) "Invalid value for eccentricity")) ((Gen.lcc.Lcc.from_radians (α := α)) frame.earth (0.0 : α) phi0 lat1 lat2'6 frame.k0)
  let lcc := t'7
  let batch := Gen.engine.LccBatch.mk lcc
  return Gen.engine.Classic.toStep (α := α) ((Gen.engine.Classic.new (α := α)) frame (Gen.lcc.Lcc.toKernel (α := α) lcc))

@[nospecialize] def Gen.engine.build_merc {α : Type} [Num α] (params : Gen.engine.Params) (frame : (Gen.engine.Frame α)) : (Except Gen.engine.CreateError (Gen.engine.Step α)) := do
  let mut k0 := frame.k0
  let t'1 ← Gen.engine.Params.radians (α := α) params "lat_ts"
  match t'1 with
  | some lat_ts =>
    if (Num.abs lat_ts) ≥ (Rs.fracPi2 : α) then
      throw ((Gen.engine.CreateError.illegal (α := α)) "Invalid value for lat_ts: |lat_ts| should be <= 90°")
    k0 := if Num.eq (Gen.ellipsoid.Ellipsoid.es' (α := α) frame.earth) (0.0 : α) then (Num.cos lat_ts) else ((Gen.projmath.msfn (α := α)) (Num.sin lat_ts) (Num.cos lat_ts) (Gen.ellipsoid.Ellipsoid.es' (α := α) frame.earth))
  | _ =>
    pure ()
  let mut t'2 : (Gen.merc.Mercator α) := default
  if Num.eq (Gen.ellipsoid.Ellipsoid.es' (α := α) frame.earth) (0.0 : α) then
    let t'3 ← Except.mapError (fun (_ : Gen.error.ProjectionError) => Gen.engine.CreateError.IllegalValue "k_0") ((Gen.merc.Mercator.try_sphere (α := α)) (Gen.ellipsoid.Ellipsoid.a' (α := α) frame.earth) (0.0 : α) k0 (0.0 : α) (0.0 : α))
    t'2 := t'3
  else
    let t'4 ← Except.mapError (fun (_ : Gen.error.ProjectionError) => Gen.engine.CreateError.IllegalValue "k_0") ((Gen.merc.Mercator.try_ellipsoid (α := α)) frame.earth (0.0 : α) k0 (0.0 : α) (0.0 : α))
    t'2 := t'4
  let merc := t'2
  return Gen.engine.Classic.toStep (α := α) ((Gen.engine.Classic.new (α := α)) frame (Gen.merc.Mercator.toKernel (α := α) merc))

@[nospecialize] def Gen.engine.classic_approx {α : Type} [Num α] (frame : (Gen.engine.Frame α)) : (Gen.engine.Step α) :=
  (let kernel := (Gen.tmerc_approx.ApproxTmerc.from_radians (α := α)) frame.earth (0.0 : α) frame.phi0 frame.k0 (0.0 : α) (0.0 : α); Gen.engine.Classic.toStep (α := α) ((Gen.engine.Classic.new (α := α)) frame (Gen.tmerc_approx.ApproxTmerc.toKernel (α := α) kernel)))

@[nospecialize] def Gen.engine.build_tmerc {α : Type} [Num α] (params : Gen.engine.Params) (frame : (Gen.engine.Frame α)) : (Except Gen.engine.CreateError (Gen.engine.Step α)) := do
  let t'1 ← (Gen.engine.tmerc_algo (α := α)) params
  let algo := t'1
  if Num.eq (Gen.ellipsoid.Ellipsoid.es' (α := α) frame.earth) (0.0 : α) then
    return (Gen.engine.sphere_tmerc_step (α := α)) frame
  let t'2 := algo
  match t'2 with
  | Gen.engine.TmercAlgo.Evenden =>
    return (Gen.engine.classic_approx (α := α)) frame
  | Gen.engine.TmercAlgo.Exact =>
    return (Gen.engine.classic_tmerc (α := α)) frame
  | Gen.engine.TmercAlgo.Auto =>
    if (((Gen.engine.auto_is_exact_only (α := α)) (Gen.ellipsoid.Ellipsoid.es' (α := α) frame.earth) frame.phi0 frame.k0) = true) then
      return (Gen.engine.classic_tmerc (α := α)) frame
    else
      match t'2 with
      | Gen.engine.TmercAlgo.Auto =>
        let t'7 ← (Gen.engine.exact_from_frame (α := α)) frame
        let exact' := t'7
        let t'8 ← (Gen.engine.approx_from_degrees (α := α)) frame (Rs.toDegrees frame.lam0) (Rs.toDegrees frame.phi0) frame.k0 frame.x0 frame.y0
        let approx := t'8
        return (Gen.engine.native_auto (α := α)) frame exact' approx frame.lam0 frame.x0 frame.y0 (Gen.ellipsoid.Ellipsoid.ra' (α := α) frame.earth)
      | _ =>
        throw default
  | _ =>
    match t'2 with
    | Gen.engine.TmercAlgo.Auto =>
      let t'10 ← (Gen.engine.exact_from_frame (α := α)) frame
      let exact' := t'10
      let t'11 ← (Gen.engine.approx_from_degrees (α := α)) frame (Rs.toDegrees frame.lam0) (Rs.toDegrees frame.phi0) frame.k0 frame.x0 frame.y0
      let approx := t'11
      return (Gen.engine.native_auto (α := α)) frame exact' approx frame.lam0 frame.x0 frame.y0 (Gen.ellipsoid.Ellipsoid.ra' (α := α) frame.earth)
    | _ =>
      throw default

@[nospecialize] def Gen.engine.build_utm {α : Type} [Num α] (params : Gen.engine.Params) (frame : (Gen.engine.Frame α)) : (Except Gen.engine.CreateError (Gen.engine.Step α)) := do
  if Num.eq (Gen.ellipsoid.Ellipsoid.es' (α := α) frame.earth) (0.0 : α) then
    throw ((Gen.engine.CreateError.illegal (α := α)) "Invalid value for eccentricity: it should not be zero")
  if ¬ ((decide ((-1000.0 : α) ≤ frame.lam0) && decide (frame.lam0 ≤ (1000.0 : α))) = true) then
    throw ((Gen.engine.CreateError.illegal (α := α)) "Invalid value for lon_0")
  let invalid_zone := fun (_ : Unit) => (Gen.engine.CreateError.illegal (α := α)) "Invalid value for zone"
  let mut t'1 : Int := default
  match Gen.engine.Params.text (α := α) params "zone" with
  | some _ =>
    let t'2 ← Except.mapError (fun (_ : Gen.engine.CreateError) => invalid_zone ()) (Gen.engine.Params.integer (α := α) params "zone")
    let t'3 ← Rs.okOr t'2 (invalid_zone ())
    t'1 := t'3
  | none =>
    let index := Num.floor (((((Gen.angle.adjlon (α := α)) frame.lam0) + (Num.pi : α)) * (30.0 : α)) / (Num.pi : α))
    t'1 := (((Rs.rangeI (0 : Int) (60 : Int)).reverse.find? (fun (zone : Int) => decide ((Num.ofInt zone : α) ≤ index))).getD (0 : Int)) + (1 : Int)
  let zone := t'1
  let t'4 ← Except.mapError (fun (_ : Unit) => invalid_zone ()) (if 0 ≤ zone ∧ zone ≤ (2 ^ 32 - 1) then Except.ok zone else Except.error ())
  let zone'5 := t'4
  let t'6 ← Except.mapError (fun (_ : Gen.error.ProjectionError) => invalid_zone ()) ((Gen.tmerc.UtmZone.try_new (α := α)) zone'5)
  let zone'7 := t'6
  let hemisphere := if (Gen.engine.Params.is_on (α := α) params "south") = true then Gen.tmerc.Hemisphere.South else Gen.tmerc.Hemisphere.North
  let t'8 ← (Gen.engine.tmerc_algo (α := α)) params
  let algo := t'8
  let lon0 := (((Num.ofInt (Gen.tmerc.UtmZone.number (α := α) zone'7) : α) - (0.5 : α)) * (6.0 : α)) - (180.0 : α)
  let y0 := match hemisphere with | Gen.tmerc.Hemisphere.North => (0.0 : α) | Gen.tmerc.Hemisphere.South => (10000000.0 : α)
  let lam0 := (Gen.tmerc.utm_central_meridian (α := α)) zone'7
  let k0 := (0.9996 : α)
  let exact' := fun (_ : Unit) => Except.mapError (fun (_ : Gen.error.ProjectionError) => Gen.engine.CreateError.IllegalValue "zone") ((Gen.tmerc.Tmerc.utm (α := α)) zone'7 hemisphere frame.earth)
  let approx := fun (_ : Unit) => (Gen.engine.approx_from_degrees (α := α)) frame lon0 (0.0 : α) k0 (500000.0 : α) y0
  let mut utm_frame := frame
  utm_frame := ({ utm_frame with lam0 := lam0 } : (Gen.engine.Frame α))
  utm_frame := ({ utm_frame with phi0 := (0.0 : α) } : (Gen.engine.Frame α))
  utm_frame := ({ utm_frame with k0 := k0 } : (Gen.engine.Frame α))
  utm_frame := ({ utm_frame with x0 := (500000.0 : α) } : (Gen.engine.Frame α))
  utm_frame := ({ utm_frame with y0 := y0 } : (Gen.engine.Frame α))
  let t'9 := algo
  match t'9 with
  | Gen.engine.TmercAlgo.Evenden =>
    return (Gen.engine.classic_approx (α := α)) utm_frame
  | Gen.engine.TmercAlgo.Exact =>
    return (Gen.engine.classic_tmerc (α := α)) utm_frame
  | Gen.engine.TmercAlgo.Auto =>
    if (((Gen.engine.auto_is_exact_only (α := α)) (Gen.ellipsoid.Ellipsoid.es' (α := α) frame.earth) (0.0 : α) k0) = true) then
      return (Gen.engine.classic_tmerc (α := α)) utm_frame
    else
      match t'9 with
      | Gen.engine.TmercAlgo.Auto =>
        let t'14 ← exact' ()
        let t'15 ← approx ()
        return (Gen.engine.native_auto (α := α)) frame t'14 t'15 lam0 (500000.0 : α) y0 (Gen.ellipsoid.Ellipsoid.ra' (α := α) frame.earth)
      | _ =>
        throw default
  | _ =>
    match t'9 with
    | Gen.engine.TmercAlgo.Auto =>
      let t'17 ← exact' ()
      let t'18 ← approx ()
      return (Gen.engine.native_auto (α := α)) frame t'17 t'18 lam0 (500000.0 : α) y0 (Gen.ellipsoid.Ellipsoid.ra' (α := α) frame.earth)
    | _ =>
      throw default

@[nospecialize] def Gen.engine.Operation.forward {α : Type} [Num α] (self : (Gen.engine.Operation α)) (coord : (Gen.engine.Coord α)) : (Except Gen.engine.TransformError (Gen.engine.Coord α)) :=
  self.step.forward coord

@[nospecialize] def Gen.engine.Operation.inverse {α : Type} [Num α] (self : (Gen.engine.Operation α)) (coord : (Gen.engine.Coord α)) : (Except Gen.engine.TransformError (Gen.engine.Coord α)) :=
  self.step.inverse coord

@[nospecialize] def Gen.engine.Operation.parameters' {α : Type} [Num α] (self : (Gen.engine.Operation α)) : (Array Gen.engine.ParamUse) :=
  self.parameters

@[nospecialize] def Gen.engine.Operation.unit_projection {α : Type} [Num α] (self : (Gen.engine.Operation α)) : (Option (Gen.engine.UnitProjection α)) :=
  self.step.unit_projection

@[nospecialize] def Gen.engine.Operation.forward_batch {α : Type} [Num α] (self : (Gen.engine.Operation α)) (coords : (Array (Gen.engine.Coord α))) (failed : (Array (Option Gen.engine.TransformError))) : ((Array (Gen.engine.Coord α)) × (Array (Option Gen.engine.TransformError))) := Id.run do
  let mut coords := coords
  let mut failed := failed
  let (t'2, t'3) := self.step.forward_batch coords failed
  coords := t'2
  failed := t'3
  return (coords, failed)

@[nospecialize] def Gen.engine.Operation.inverse_batch {α : Type} [Num α] (self : (Gen.engine.Operation α)) (coords : (Array (Gen.engine.Coord α))) (failed : (Array (Option Gen.engine.TransformError))) : ((Array (Gen.engine.Coord α)) × (Array (Option Gen.engine.TransformError))) := Id.run do
  let mut coords := coords
  let mut failed := failed
  let (t'2, t'3) := self.step.inverse_batch coords failed
  coords := t'2
  failed := t'3
  return (coords, failed)

@[nospecialize] def Gen.engine.Operation.angular_input {α : Type} [Num α] (self : (Gen.engine.Operation α)) (inverse : Bool) : Bool :=
  if inverse = true then self.step.angular_output_forward else self.step.angular_input_forward

@[nospecialize] def Gen.engine.Operation.angular_output {α : Type} [Num α] (self : (Gen.engine.Operation α)) (inverse : Bool) : Bool :=
  if inverse = true then self.step.angular_input_forward else self.step.angular_output_forward

@[nospecialize] def Gen.engine.Operation.degree_output {α : Type} [Num α] (self : (Gen.engine.Operation α)) (inverse : Bool) : Bool :=
  if inverse = true then self.step.degree_input_forward else self.step.degree_output_forward

@[nospecialize] def Gen.engine.Operation.has_inverse {α : Type} [Num α] (self : (Gen.engine.Operation α)) : Bool :=
  (let probe := ((Gen.network.with_inverse_probe (α := α)) (fun (_ : Unit) => Gen.engine.Operation.inverse (α := α) self ((Gen.engine.Coord.xy (α := α)) (0.0 : α) (0.0 : α))) : (Except Gen.engine.TransformError (Gen.engine.Coord α))); !(match probe with | .error Gen.engine.TransformError.NoInverse => true | _ => false))

structure Gen.engine.CrsPipeline (α : Type) where
  operation : (Gen.engine.Operation α)
  lat_or_northing_first : Bool
deriving Inhabited

@[nospecialize] def Gen.engine.Operation.computes_height {α : Type} [Num α] (self : (Gen.engine.Operation α)) : Bool :=
  self.step.computes_height

@[nospecialize] def Gen.engine.Operation.distance_ellipsoid {α : Type} [Num α] (self : (Gen.engine.Operation α)) : (α × α) :=
  self.step.distance_ellipsoid

@[nospecialize] def Gen.engine.Operation.factors_in_metres {α : Type} [Num α] (self : (Gen.engine.Operation α)) (lon : α) (lat : α) (to_metre : α) : (Except Gen.engine.TransformError (Gen.gie_api.Factors α)) := do
  let t'1 ← (Gen.gie_api.check_factor_range (α := α)) lon lat
  let (a, es) := Gen.engine.Operation.distance_ellipsoid (α := α) self
  let lat'2 := (Gen.gie_api.inside_pole (α := α)) lat (Gen.gie_api.DEFAULT_STEP (α := α) : α)
  let point := (fun (l : α) (p : α) => (do
          let t'3 ← Gen.engine.Operation.forward (α := α) self ({ x := l, y := p, z := (0.0 : α), t := (0.0 : α) } : (Gen.engine.Coord α))
          let out := t'3
          return ((out.x * to_metre) / a, (out.y * to_metre) / a)))
  let t'4 ← (Gen.gie_api.pj_deriv (α := α)) lon lat'2 (Gen.gie_api.DEFAULT_STEP (α := α) : α) point
  let t'5 := t'4
  let x_l := Rs.idx t'5 0
  let y_p := Rs.idx t'5 1
  let x_p := Rs.idx t'5 2
  let y_l := Rs.idx t'5 3
  (Gen.gie_api.factors_from_derivatives (α := α)) x_l y_p x_p y_l lat'2 es ((1.0 : α) - es)

@[nospecialize] def Gen.engine.Operation.output_to_metre {α : Type} [Num α] (self : (Gen.engine.Operation α)) : α :=
  self.step.output_to_metre

@[nospecialize] def Gen.engine.Operation.factors {α : Type} [Num α] (self : (Gen.engine.Operation α)) (lon : α) (lat : α) : (Except Gen.engine.TransformError (Gen.gie_api.Factors α)) :=
  match Gen.engine.Operation.unit_projection (α := α) self with | some unit => (Gen.gie_api.unit_factors (α := α)) unit lon lat | none => Gen.engine.Operation.factors_in_metres (α := α) self lon lat (Gen.engine.Operation.output_to_metre (α := α) self)

@[nospecialize] def Gen.engine.CartStep.forward_batch {α : Type} [Num α] (self : (Gen.engine.CartStep α)) (coords : (Array (Gen.engine.Coord α))) (failed : (Array (Option Gen.engine.TransformError))) : ((Array (Gen.engine.Coord α)) × (Array (Option Gen.engine.TransformError))) := Id.run do
  let mut coords := coords
  let mut failed := failed
  let (t'2, t'3) := Gen.engine.cart_batch.forward (α := α) self coords failed
  coords := t'2
  failed := t'3
  return (coords, failed)

@[nospecialize] def Gen.engine.CartStep.inverse_batch {α : Type} [Num α] (self : (Gen.engine.CartStep α)) (coords : (Array (Gen.engine.Coord α))) (failed : (Array (Option Gen.engine.TransformError))) : ((Array (Gen.engine.Coord α)) × (Array (Option Gen.engine.TransformError))) := Id.run do
  let mut coords := coords
  let mut failed := failed
  let (t'2, t'3) := Gen.engine.cart_batch.inverse (α := α) self coords failed
  coords := t'2
  failed := t'3
  return (coords, failed)

@[nospecialize] def Gen.engine.Operation.context' {α : Type} [Num α] (self : (Gen.engine.Operation α)) : Gen.context.Context :=
  self.context

@[nospecialize] def Gen.engine.Operation.fmt {α : Type} [Num α] (self : (Gen.engine.Operation α)) (f : String) : (Except Unit String) := do
  let mut f := f
  let t'1 := f
  f := f ++ "Operation"
  .ok ()
  return f

@[nospecialize] def Gen.engine.Operation.roundtrip {α : Type} [Num α] (self : (Gen.engine.Operation α)) (direction : Gen.proj.Direction) (steps : Int) (coord : (Gen.engine.Coord α)) : (Except Gen.engine.TransformError ((Gen.engine.Coord α) × α)) := do
  let inverse := decide (direction = Gen.proj.Direction.Inverse)
  let back := fun (c : (Gen.engine.Coord α)) => if inverse = true then (Gen.engine.Operation.forward (α := α) self c) else (Gen.engine.Operation.inverse (α := α) self c)
  let step := fun (c : (Gen.engine.Coord α)) => if inverse = true then (Gen.engine.Operation.inverse (α := α) self c) else (Gen.engine.Operation.forward (α := α) self c)
  let origin := coord
  let t'1 ← step origin
  let mut t := t'1
  for _ in Rs.rangeI (0 : Int) (steps - (1 : Int)) do
    let t'2 ← back t
    let t'3 ← step t'2
    t := t'3
  let t'4 ← back t
  t := t'4
  let all_nan := (((Num.isNan t.x) && (Num.isNan t.y)) && (Num.isNan t.z)) && (Num.isNan t.t)
  let origin_nan := ((Num.isNan origin.x) || (Num.isNan origin.y)) || (Num.isNan origin.z)
  if (origin_nan = true) ∧ (all_nan = true) then
    return (t, (0.0 : α))
  let distance := if (Gen.engine.Operation.angular_input (α := α) self inverse) = true then (let (a, es) := Gen.engine.Operation.distance_ellipsoid (α := α) self; (Gen.engine.lpz_dist (α := α)) a es origin t) else ((Gen.engine.xyz_dist (α := α)) origin t)
  return (t, distance)

@[nospecialize] def Gen.engine.Operation.set_context {α : Type} [Num α] (self : (Gen.engine.Operation α)) (context : Gen.context.Context) : (Gen.engine.Operation α) := Id.run do
  let mut self := self
  self := ({ self with context := context } : (Gen.engine.Operation α))
  return self

@[nospecialize] def Gen.engine.Operation.transform_array {α : Type} [Num α] (self : (Gen.engine.Operation α)) (direction : Gen.proj.Direction) (points : (Array (Gen.engine.Coord α))) : (Except Gen.gie_api.BatchError (Array (Gen.engine.Coord α))) := do
  let mut points := points
  let mut first : (Option Gen.engine.TransformError) := none
  let mut uniform := true
  for t'2 in Rs.rangeI 0 (Int.ofNat points.size) do
    let t'5 := t'2
    let result := match direction with | Gen.proj.Direction.Forward => Gen.engine.Operation.forward (α := α) self (Rs.idx points t'5) | Gen.proj.Direction.Inverse => Gen.engine.Operation.inverse (α := α) self (Rs.idx points t'5)
    match result with
    | .ok value =>
      points := Rs.setIdx points t'5 value
    | .error error =>
      points := Rs.setIdx points t'5 ({ x := (Num.infinity : α), y := (Num.infinity : α), z := (Num.infinity : α), t := (Num.infinity : α) } : (Gen.engine.Coord α))
      let t'8 := first
      match t'8 with
      | none =>
        first := some error
      | some seen =>
        if (seen ≠ error) then
          uniform := false
        else
          match t'8 with
          | some _ =>
            pure ()
          | _ =>
            throw default
      | _ =>
        match t'8 with
        | some _ =>
          pure ()
        | _ =>
          throw default
  let t'13 := first
  match t'13 with
  | none =>
    return points
  | some error =>
    if (uniform = true) then
      throw (Gen.gie_api.BatchError.Uniform error)
    else
      match t'13 with
      | some _ =>
        throw Gen.gie_api.BatchError.Mixed
      | _ =>
        throw default
  | _ =>
    match t'13 with
    | some _ =>
      throw Gen.gie_api.BatchError.Mixed
    | _ =>
      throw default

end ProjModel
