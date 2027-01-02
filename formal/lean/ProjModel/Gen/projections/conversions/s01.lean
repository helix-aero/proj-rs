-- Written by formal/extract from src/projections/conversions.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.angle
import ProjModel.Gen.ellipsoid
import ProjModel.Gen.engine.plan.s00
import ProjModel.Gen.engine.s00
import ProjModel.Gen.projections.conversions.s00

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.projections.conversions.Noop.forward {α : Type} [Num α] (self : Gen.projections.conversions.Noop) (coord : (Gen.engine.Coord α)) : (Except Gen.engine.TransformError (Gen.engine.Coord α)) :=
  .ok coord

@[nospecialize] def Gen.projections.conversions.Noop.input_kind {α : Type} [Num α] (self : Gen.projections.conversions.Noop) : Gen.engine.IoKind :=
  Gen.engine.IoKind.Any

@[nospecialize] def Gen.projections.conversions.Noop.inverse {α : Type} [Num α] (self : Gen.projections.conversions.Noop) (coord : (Gen.engine.Coord α)) : (Except Gen.engine.TransformError (Gen.engine.Coord α)) :=
  .ok coord

@[nospecialize] def Gen.projections.conversions.Noop.output_kind {α : Type} [Num α] (self : Gen.projections.conversions.Noop) : Gen.engine.IoKind :=
  Gen.engine.IoKind.Any

@[nospecialize] def Gen.projections.conversions.PushPop.create {α : Type} [Num α] (params : Gen.engine.Params) (role : Gen.projections.conversions.Role) : (Except Gen.engine.CreateError Gen.projections.conversions.PushPop) :=
  .ok ({ axes := #[Gen.engine.Params.flag (α := α) params "v_1", Gen.engine.Params.flag (α := α) params "v_2", Gen.engine.Params.flag (α := α) params "v_3", Gen.engine.Params.flag (α := α) params "v_4"], role := role } : Gen.projections.conversions.PushPop)

@[nospecialize] def Gen.projections.conversions.PushPop.forward {α : Type} [Num α] (self : Gen.projections.conversions.PushPop) (coord : (Gen.engine.Coord α)) : (Except Gen.engine.TransformError (Gen.engine.Coord α)) :=
  .ok coord

@[nospecialize] def Gen.projections.conversions.apply_stack {α : Type} [Num α] (axes : (Array Bool)) (coord : (Gen.engine.Coord α)) (stack : (Gen.engine.PipelineStack α)) (act : Gen.projections.conversions.StackAct) : ((Gen.engine.Coord α) × (Gen.engine.PipelineStack α)) := Id.run do
  let mut stack := stack
  let mut values := #[coord.x, coord.y, coord.z, coord.t]
  for (index, selected) in axes.mapIdx fun k x => ((k : Int), x) do
    if ¬ (selected = true) then
      continue
    match act with
    | Gen.projections.conversions.StackAct.Push =>
      let t'3 := Gen.engine.PipelineStack.push_axis (α := α) stack index (Rs.idx values index)
      stack := t'3
    | Gen.projections.conversions.StackAct.Pop =>
      let (t'5, t'6) := Gen.engine.PipelineStack.pop_axis (α := α) stack index
      stack := t'6
      match t'5 with
      | some value =>
        values := Rs.setIdx values index value
      | _ =>
        pure ()
  return (({ x := Rs.idx values (0 : Int), y := Rs.idx values (1 : Int), z := Rs.idx values (2 : Int), t := Rs.idx values (3 : Int) } : (Gen.engine.Coord α)), stack)

@[nospecialize] def Gen.projections.conversions.PushPop.forward_in_pipeline {α : Type} [Num α] (self : Gen.projections.conversions.PushPop) (coord : (Gen.engine.Coord α)) (stack : (Gen.engine.PipelineStack α)) : (Except Gen.engine.TransformError ((Gen.engine.Coord α) × (Gen.engine.PipelineStack α))) := do
  let mut stack := stack
  let (t'1, t'2) := Gen.projections.conversions.apply_stack (α := α) self.axes coord stack ((Gen.projections.conversions.PushPop.act (α := α)) self.role Gen.projections.conversions.Direction.Forward)
  stack := t'2
  return (t'1, stack)

@[nospecialize] def Gen.projections.conversions.PushPop.input_kind {α : Type} [Num α] (self : Gen.projections.conversions.PushPop) : Gen.engine.IoKind :=
  Gen.engine.IoKind.Any

@[nospecialize] def Gen.projections.conversions.PushPop.inverse {α : Type} [Num α] (self : Gen.projections.conversions.PushPop) (coord : (Gen.engine.Coord α)) : (Except Gen.engine.TransformError (Gen.engine.Coord α)) :=
  .ok coord

@[nospecialize] def Gen.projections.conversions.PushPop.inverse_in_pipeline {α : Type} [Num α] (self : Gen.projections.conversions.PushPop) (coord : (Gen.engine.Coord α)) (stack : (Gen.engine.PipelineStack α)) : (Except Gen.engine.TransformError ((Gen.engine.Coord α) × (Gen.engine.PipelineStack α))) := do
  let mut stack := stack
  let (t'1, t'2) := Gen.projections.conversions.apply_stack (α := α) self.axes coord stack ((Gen.projections.conversions.PushPop.act (α := α)) self.role Gen.projections.conversions.Direction.Inverse)
  stack := t'2
  return (t'1, stack)

@[nospecialize] def Gen.projections.conversions.PushPop.output_kind {α : Type} [Num α] (self : Gen.projections.conversions.PushPop) : Gen.engine.IoKind :=
  Gen.engine.IoKind.Any

@[nospecialize] def Gen.projections.conversions.PushPop.stack_op {α : Type} [Num α] (self : Gen.projections.conversions.PushPop) (inverse : Bool) : (Option Gen.engine.plan.StackOp) :=
  (let direction := if inverse = true then Gen.projections.conversions.Direction.Inverse else Gen.projections.conversions.Direction.Forward; let push := match (Gen.projections.conversions.PushPop.act (α := α)) self.role direction with | Gen.projections.conversions.StackAct.Push => true | _ => false; some ((Gen.engine.plan.StackOp.new (α := α)) self.axes push))

@[nospecialize] def Gen.projections.conversions.optional_number {α : Type} [Num α] (params : Gen.engine.Params) (key : String) : (Except Gen.engine.CreateError (Option α)) := do
  if ¬ ((Gen.engine.Params.flag (α := α) params key) = true) then
    return none
  let t'1 ← Gen.engine.Params.number (α := α) params key
  return some (t'1.getD (0.0 : α))

@[nospecialize] def Gen.projections.conversions.Set.create {α : Type} [Num α] (params : Gen.engine.Params) : (Except Gen.engine.CreateError (Gen.projections.conversions.Set α)) := do
  let t'1 ← (Gen.projections.conversions.optional_number (α := α)) params "v_1"
  let t'2 ← (Gen.projections.conversions.optional_number (α := α)) params "v_2"
  let t'3 ← (Gen.projections.conversions.optional_number (α := α)) params "v_3"
  let t'4 ← (Gen.projections.conversions.optional_number (α := α)) params "v_4"
  return ({ values := #[t'1, t'2, t'3, t'4] } : (Gen.projections.conversions.Set α))

@[nospecialize] def Gen.projections.conversions.Set.apply {α : Type} [Num α] (self : (Gen.projections.conversions.Set α)) (coord : (Gen.engine.Coord α)) : (Gen.engine.Coord α) :=
  ({ x := (Rs.idx self.values (0 : Int)).getD coord.x, y := (Rs.idx self.values (1 : Int)).getD coord.y, z := (Rs.idx self.values (2 : Int)).getD coord.z, t := (Rs.idx self.values (3 : Int)).getD coord.t } : (Gen.engine.Coord α))

@[nospecialize] def Gen.projections.conversions.Set.forward {α : Type} [Num α] (self : (Gen.projections.conversions.Set α)) (coord : (Gen.engine.Coord α)) : (Except Gen.engine.TransformError (Gen.engine.Coord α)) :=
  .ok (Gen.projections.conversions.Set.apply (α := α) self coord)

@[nospecialize] def Gen.projections.conversions.Set.input_kind {α : Type} [Num α] (self : (Gen.projections.conversions.Set α)) : Gen.engine.IoKind :=
  Gen.engine.IoKind.Any

@[nospecialize] def Gen.projections.conversions.Set.inverse {α : Type} [Num α] (self : (Gen.projections.conversions.Set α)) (coord : (Gen.engine.Coord α)) : (Except Gen.engine.TransformError (Gen.engine.Coord α)) :=
  .ok (Gen.projections.conversions.Set.apply (α := α) self coord)

@[nospecialize] def Gen.projections.conversions.Set.output_kind {α : Type} [Num α] (self : (Gen.projections.conversions.Set α)) : Gen.engine.IoKind :=
  Gen.engine.IoKind.Any

@[nospecialize] def Gen.projections.conversions.parse_time {α : Type} [Num α] (params : Gen.engine.Params) (key : String) : (Except Gen.engine.CreateError (Option Gen.projections.conversions.TimeUnit)) := do
  let unknown := fun (_ : Unit) => (Gen.engine.CreateError.illegal (α := α)) ("unknown " ++ key ++ " unit")
  let some text := Gen.engine.Params.text (α := α) params key
    | if (Gen.engine.Params.flag (α := α) params key) = true then
        throw (unknown ())
      return none
  Rs.okOr (Option.map some ((Gen.projections.conversions.TimeUnit.parse (α := α)) text)) (unknown ())

@[nospecialize] def Gen.projections.conversions.same_family {α : Type} [Num α] (left : (Option Bool)) (right : (Option Bool)) (key : String) : (Except Gen.engine.CreateError Unit) := do
  match (left, right) with
  | (some left'1, some right'2) =>
    if left'1 ≠ right'2 then
      let prefix' := Rs.trimEndMatches key (Rs.pStr "_in")
      throw ((Gen.engine.CreateError.illegal (α := α)) ("inconsistent unit type between " ++ prefix' ++ "_in and " ++ prefix' ++ "_out"))
  | _ =>
    pure ()
  return ()

@[nospecialize] def Gen.projections.conversions.resolve_unit {α : Type} [Num α] (text : String) (key : String) : (Except Gen.engine.CreateError (Gen.projections.conversions.Resolved α)) := do
  match (Gen.projections.conversions.named_units (α := α)).find? (fun (unit : (Gen.projections.conversions.NamedUnit α)) => decide (unit.id' = text)) with
  | some unit =>
    return ({ factor := unit.factor, linear := some unit.linear, horizontal := unit.horizontal } : (Gen.projections.conversions.Resolved α))
  | _ =>
    pure ()
  let unknown := fun (_ : Unit) => (Gen.engine.CreateError.illegal (α := α)) ("unknown " ++ key ++ " unit")
  let some factor := (Gen.engine.proj_number (α := α)) text
    | throw (unknown ())
  if (Num.eq factor (0.0 : α)) ∨ (Num.eq ((1.0 : α) / factor) (0.0 : α)) then
    throw (unknown ())
  return ({ factor := factor, linear := none, horizontal := Gen.projections.conversions.Horizontal.Whatever } : (Gen.projections.conversions.Resolved α))

@[nospecialize] def Gen.projections.conversions.take_scale {α : Type} [Num α] (params : Gen.engine.Params) (key : String) : (Except Gen.engine.CreateError (Option (Gen.projections.conversions.Resolved α))) := do
  if ¬ ((Gen.engine.Params.flag (α := α) params key) = true) then
    return none
  let text := (Gen.engine.Params.text (α := α) params key).getD ""
  let t'1 ← (Gen.projections.conversions.resolve_unit (α := α)) text key
  return some t'1

@[nospecialize] def Gen.projections.conversions.UnitConvert.create {α : Type} [Num α] (params : Gen.engine.Params) (frame : (Gen.engine.Frame α)) : (Except Gen.engine.CreateError (Gen.projections.conversions.UnitConvert α)) := do
  let mut xy_factor := (1.0 : α)
  let mut z_factor := (1.0 : α)
  let mut xy_in_linear : (Option Bool) := none
  let mut xy_out_linear : (Option Bool) := none
  let mut z_in_linear : (Option Bool) := none
  let mut z_out_linear : (Option Bool) := none
  let mut left := Gen.projections.conversions.Horizontal.Whatever
  let mut right := Gen.projections.conversions.Horizontal.Whatever
  let t'1 ← (Gen.projections.conversions.take_scale (α := α)) params "xy_in"
  match t'1 with
  | some unit =>
    xy_factor := unit.factor
    xy_in_linear := unit.linear
    left := unit.horizontal
  | _ =>
    pure ()
  let t'2 ← (Gen.projections.conversions.take_scale (α := α)) params "xy_out"
  match t'2 with
  | some unit =>
    xy_factor := xy_factor / unit.factor
    xy_out_linear := unit.linear
    right := unit.horizontal
  | _ =>
    pure ()
  let t'3 ← (Gen.projections.conversions.same_family (α := α)) xy_in_linear xy_out_linear "xy_in"
  let t'4 ← (Gen.projections.conversions.take_scale (α := α)) params "z_in"
  match t'4 with
  | some unit =>
    z_factor := unit.factor
    z_in_linear := unit.linear
  | _ =>
    pure ()
  let t'5 ← (Gen.projections.conversions.take_scale (α := α)) params "z_out"
  match t'5 with
  | some unit =>
    z_factor := z_factor / unit.factor
    z_out_linear := unit.linear
  | _ =>
    pure ()
  let t'6 ← (Gen.projections.conversions.same_family (α := α)) z_in_linear z_out_linear "z_in"
  let t'7 ← (Gen.projections.conversions.parse_time (α := α)) params "t_in"
  let t'8 ← (Gen.projections.conversions.parse_time (α := α)) params "t_out"
  return ({ xy_factor := xy_factor, z_factor := z_factor, t_in := t'7, t_out := t'8, left := left, right := right, lam0 := frame.lam0, from_greenwich := frame.from_greenwich, z0 := frame.z0, vfr_meter := frame.vfr_meter, over := frame.over, geoc := frame.geoc, lon_wrap := frame.lon_wrap, a := Gen.ellipsoid.Ellipsoid.a' (α := α) frame.earth, es := Gen.ellipsoid.Ellipsoid.es' (α := α) frame.earth } : (Gen.projections.conversions.UnitConvert α))

@[nospecialize] def Gen.projections.conversions.UnitConvert.affine {α : Type} [Num α] (self : (Gen.projections.conversions.UnitConvert α)) (inverse : Bool) : (Option (Gen.engine.plan.Affine α)) := Id.run do
  if (self.t_in.isSome = true) ∨ (self.t_out.isSome = true) then
    return none
  if inverse = true then
    if self.left = Gen.projections.conversions.Horizontal.Radians then
      return none
    return some ((Gen.engine.plan.Affine.scale (α := α)) ((1.0 : α) / self.xy_factor) ((1.0 : α) / self.z_factor))
  if (self.right = Gen.projections.conversions.Horizontal.Radians) ∧ (((¬ Num.eq self.vfr_meter (1.0 : α)) ∨ (¬ Num.eq self.z0 (0.0 : α))) ∨ (self.lon_wrap.isSome = true)) then
    return none
  return some ((Gen.engine.plan.Affine.scale (α := α)) self.xy_factor self.z_factor)

@[nospecialize] def Gen.projections.conversions.convert_time {α : Type} [Num α] (time : α) (t_in : (Option Gen.projections.conversions.TimeUnit)) (t_out : (Option Gen.projections.conversions.TimeUnit)) : (Except Gen.engine.TransformError α) := do
  let mut time := time
  if ¬ ((Num.isFinite time) = true) then
    return time
  match t_in with
  | some unit =>
    let t'2 ← Rs.okOr (Gen.projections.conversions.TimeUnit.to_mjd (α := α) unit time) Gen.engine.TransformError.OutsideDomain
    time := t'2
  | _ =>
    pure ()
  match t_out with
  | some unit =>
    if unit = Gen.projections.conversions.TimeUnit.Yyyymmdd then
      time := time + ((Option.map (Gen.projections.conversions.TimeUnit.day_rounding (α := α)) t_in).getD (0.0 : α))
    let t'5 ← Rs.okOr (Gen.projections.conversions.TimeUnit.leave_mjd (α := α) unit time) Gen.engine.TransformError.OutsideDomain
    time := t'5
  | _ =>
    pure ()
  return time

@[nospecialize] def Gen.projections.conversions.convert_time_inverse {α : Type} [Num α] (time : α) (t_in : (Option Gen.projections.conversions.TimeUnit)) (t_out : (Option Gen.projections.conversions.TimeUnit)) : (Except Gen.engine.TransformError α) :=
  (Gen.projections.conversions.convert_time (α := α)) time t_out t_in

@[nospecialize] def Gen.projections.conversions.UnitConvert.convert {α : Type} [Num α] (self : (Gen.projections.conversions.UnitConvert α)) (coord : (Gen.engine.Coord α)) (inverse : Gen.projections.conversions.Direction) : (Except Gen.engine.TransformError (Gen.engine.Coord α)) := do
  let mut coord := coord
  let (xy_factor, z_factor) := match inverse with | Gen.projections.conversions.Direction.Forward => (self.xy_factor, self.z_factor) | Gen.projections.conversions.Direction.Inverse => ((1.0 : α) / self.xy_factor, (1.0 : α) / self.z_factor)
  coord := ({ coord with x := coord.x * xy_factor } : (Gen.engine.Coord α))
  coord := ({ coord with y := coord.y * xy_factor } : (Gen.engine.Coord α))
  coord := ({ coord with z := coord.z * z_factor } : (Gen.engine.Coord α))
  let t'1 ← match inverse with | Gen.projections.conversions.Direction.Forward => (Gen.projections.conversions.convert_time (α := α)) coord.t self.t_in self.t_out | Gen.projections.conversions.Direction.Inverse => (Gen.projections.conversions.convert_time_inverse (α := α)) coord.t self.t_in self.t_out
  coord := ({ coord with t := t'1 } : (Gen.engine.Coord α))
  return coord

@[nospecialize] def Gen.projections.conversions.UnitConvert.forward {α : Type} [Num α] (self : (Gen.projections.conversions.UnitConvert α)) (coord : (Gen.engine.Coord α)) : (Except Gen.engine.TransformError (Gen.engine.Coord α)) := do
  let t'1 ← Gen.projections.conversions.UnitConvert.convert (α := α) self coord Gen.projections.conversions.Direction.Forward
  let mut coord'2 := t'1
  if self.right = Gen.projections.conversions.Horizontal.Radians then
    coord'2 := ({ coord'2 with x := (Gen.engine.wrap_longitude (α := α)) self.lon_wrap coord'2.x } : (Gen.engine.Coord α))
    coord'2 := ({ coord'2 with z := self.vfr_meter * (coord'2.z + self.z0) } : (Gen.engine.Coord α))
  return coord'2

@[nospecialize] def Gen.projections.conversions.Horizontal.kind {α : Type} [Num α] (self : Gen.projections.conversions.Horizontal) : Gen.engine.IoKind :=
  match self with | Gen.projections.conversions.Horizontal.Whatever => Gen.engine.IoKind.Any | Gen.projections.conversions.Horizontal.Radians => Gen.engine.IoKind.Angular | Gen.projections.conversions.Horizontal.Degrees => Gen.engine.IoKind.Degrees

@[nospecialize] def Gen.projections.conversions.UnitConvert.input_kind {α : Type} [Num α] (self : (Gen.projections.conversions.UnitConvert α)) : Gen.engine.IoKind :=
  Gen.projections.conversions.Horizontal.kind (α := α) self.left

@[nospecialize] def Gen.projections.conversions.UnitConvert.inverse {α : Type} [Num α] (self : (Gen.projections.conversions.UnitConvert α)) (coord : (Gen.engine.Coord α)) : (Except Gen.engine.TransformError (Gen.engine.Coord α)) := do
  let t'1 ← Gen.projections.conversions.UnitConvert.convert (α := α) self coord Gen.projections.conversions.Direction.Inverse
  let mut coord'2 := t'1
  if self.left = Gen.projections.conversions.Horizontal.Radians then
    coord'2 := ({ coord'2 with x := coord'2.x + (self.from_greenwich + self.lam0) } : (Gen.engine.Coord α))
    if ¬ (self.over = true) then
      coord'2 := ({ coord'2 with x := (Gen.angle.adjlon (α := α)) coord'2.x } : (Gen.engine.Coord α))
    if self.geoc = true then
      coord'2 := ({ coord'2 with y := (Gen.engine.geographic_to_geocentric (α := α)) coord'2.y ((1.0 : α) - self.es) } : (Gen.engine.Coord α))
  return coord'2

@[nospecialize] def Gen.projections.conversions.UnitConvert.output_kind {α : Type} [Num α] (self : (Gen.projections.conversions.UnitConvert α)) : Gen.engine.IoKind :=
  Gen.projections.conversions.Horizontal.kind (α := α) self.right

end ProjModel
