-- Written by formal/extract from src/engine.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.context.s01
import ProjModel.Gen.engine.cart_batch.s01
import ProjModel.Gen.engine.s00
import ProjModel.Gen.engine.s01
import ProjModel.Gen.gie_api.s00
import ProjModel.Gen.gie_api.s01
import ProjModel.Gen.gpu.program
import ProjModel.Gen.network.s00
import ProjModel.Gen.proj.s00

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

structure Gen.engine.Operation (α : Type) where
  step : (Gen.engine.Step α)
  name : String
  context : Gen.context.Context
  parameters : (Array Gen.engine.ParamUse)
  reads_height : Bool
deriving Inhabited

@[nospecialize] def Gen.engine.Operation.refuse_no_place {α : Type} [Num α] (self : (Gen.engine.Operation α)) (coord : (Gen.engine.Coord α)) : (Except Gen.engine.TransformError Unit) :=
  (Gen.engine.refuse_infinite (α := α)) ({ coord with z := if self.reads_height = true then coord.z else (0.0 : α) } : (Gen.engine.Coord α))

@[nospecialize] def Gen.engine.Operation.forward {α : Type} [Num α] (self : (Gen.engine.Operation α)) (coord : (Gen.engine.Coord α)) : (Except Gen.engine.TransformError (Gen.engine.Coord α)) := do
  let t'1 ← Gen.engine.Operation.refuse_no_place (α := α) self coord
  self.step.forward coord

@[nospecialize] def Gen.engine.Operation.inverse {α : Type} [Num α] (self : (Gen.engine.Operation α)) (coord : (Gen.engine.Coord α)) : (Except Gen.engine.TransformError (Gen.engine.Coord α)) := do
  let t'1 ← Gen.engine.Operation.refuse_no_place (α := α) self coord
  self.step.inverse coord

@[nospecialize] def Gen.engine.Operation.parameters' {α : Type} [Num α] (self : (Gen.engine.Operation α)) : (Array Gen.engine.ParamUse) :=
  self.parameters

@[nospecialize] def Gen.engine.Operation.unit_projection {α : Type} [Num α] (self : (Gen.engine.Operation α)) : (Option (Gen.engine.UnitProjection α)) :=
  self.step.unit_projection

@[nospecialize] def Gen.engine.Operation.refuse_no_places {α : Type} [Num α] (self : (Gen.engine.Operation α)) (coords : (Array (Gen.engine.Coord α))) (failed : (Array (Option Gen.engine.TransformError))) : (Array (Option Gen.engine.TransformError)) := Id.run do
  let mut failed := failed
  for t'2 in Rs.rangeI 0 (Rs.imin (Int.ofNat coords.size) (Int.ofNat failed.size)) do
    let coord := Rs.idx coords t'2
    let t'5 := t'2
    if (Rs.idx failed t'5).isNone = true then
      failed := Rs.setIdx failed t'5 (Rs.errOf (Gen.engine.Operation.refuse_no_place (α := α) self coord))
  return failed

@[nospecialize] def Gen.engine.Operation.forward_batch {α : Type} [Num α] (self : (Gen.engine.Operation α)) (coords : (Array (Gen.engine.Coord α))) (failed : (Array (Option Gen.engine.TransformError))) : ((Array (Gen.engine.Coord α)) × (Array (Option Gen.engine.TransformError))) := Id.run do
  let mut coords := coords
  let mut failed := failed
  let t'2 := Gen.engine.Operation.refuse_no_places (α := α) self coords failed
  failed := t'2
  let (t'4, t'5) := self.step.forward_batch coords failed
  coords := t'4
  failed := t'5
  return (coords, failed)

@[nospecialize] def Gen.engine.Operation.inverse_batch {α : Type} [Num α] (self : (Gen.engine.Operation α)) (coords : (Array (Gen.engine.Coord α))) (failed : (Array (Option Gen.engine.TransformError))) : ((Array (Gen.engine.Coord α)) × (Array (Option Gen.engine.TransformError))) := Id.run do
  let mut coords := coords
  let mut failed := failed
  let t'2 := Gen.engine.Operation.refuse_no_places (α := α) self coords failed
  failed := t'2
  let (t'4, t'5) := self.step.inverse_batch coords failed
  coords := t'4
  failed := t'5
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

@[nospecialize] def Gen.engine.Operation.lower_gpu {α : Type} [Num α] (self : (Gen.engine.Operation α)) (way : Gen.proj.Direction) (program : (Gen.gpu.program.GpuProgram α)) : (Bool × (Gen.gpu.program.GpuProgram α)) := Id.run do
  let mut program := program
  let (t'1, t'2) := self.step.lower_gpu way program
  program := t'2
  return (t'1, program)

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
