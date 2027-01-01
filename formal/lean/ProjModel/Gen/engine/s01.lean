-- Written by formal/extract from src/engine.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.angle
import ProjModel.Gen.coord
import ProjModel.Gen.ellipsoid
import ProjModel.Gen.engine.plan.s00
import ProjModel.Gen.engine.s00
import ProjModel.Gen.error
import ProjModel.Gen.gpu.program
import ProjModel.Gen.lcc.s00
import ProjModel.Gen.merc.s00
import ProjModel.Gen.proj.s00
import ProjModel.Gen.projections.s00
import ProjModel.Gen.tmerc.s00
import ProjModel.Gen.tmerc_approx.s00

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

structure Gen.engine.Step (α : Type) where
  forward : ((Gen.engine.Coord α) → (Except Gen.engine.TransformError (Gen.engine.Coord α)))
  inverse : ((Gen.engine.Coord α) → (Except Gen.engine.TransformError (Gen.engine.Coord α)))
  angular_input_forward : Bool
  angular_output_forward : Bool
  degree_input_forward : Bool
  degree_output_forward : Bool
  pipeline_failure : ((Gen.engine.Coord α) → Bool → (Option (Option String)))
  input_kind : Gen.engine.IoKind
  output_kind : Gen.engine.IoKind
  distance_ellipsoid : (α × α)
  output_to_metre : α
  unit_projection : (Option (Gen.engine.UnitProjection α))
  computes_height : Bool
  needs_pipeline_stack : Bool
  affine : (Bool → (Option (Gen.engine.plan.Affine α)))
  stack_op : (Bool → (Option Gen.engine.plan.StackOp))
  lower_gpu : (Gen.proj.Direction → (Gen.gpu.program.GpuProgram α) → (Bool × (Gen.gpu.program.GpuProgram α)))
  forward_in_pipeline : ((Gen.engine.Coord α) → (Gen.engine.PipelineStack α) → (Except Gen.engine.TransformError ((Gen.engine.Coord α) × (Gen.engine.PipelineStack α))))
  inverse_in_pipeline : ((Gen.engine.Coord α) → (Gen.engine.PipelineStack α) → (Except Gen.engine.TransformError ((Gen.engine.Coord α) × (Gen.engine.PipelineStack α))))
  forward_batch : ((Array (Gen.engine.Coord α)) → (Array (Option Gen.engine.TransformError)) → ((Array (Gen.engine.Coord α)) × (Array (Option Gen.engine.TransformError))))
  inverse_batch : ((Array (Gen.engine.Coord α)) → (Array (Option Gen.engine.TransformError)) → ((Array (Gen.engine.Coord α)) × (Array (Option Gen.engine.TransformError))))
deriving Inhabited

@[nospecialize] def Gen.engine.Frame.from_params {α : Type} [Num α] (params : Gen.engine.Params) : (Except Gen.engine.CreateError (Gen.engine.Frame α)) := do
  match Gen.engine.Params.text (α := α) params "axis" with
  | some axis =>
    if ((Rs.slen axis) ≠ (3 : Int)) ∨ (¬ (((Rs.bytes axis).all (fun (letter : Int) => #[(101 : Int), (119 : Int), (110 : Int), (115 : Int), (117 : Int), (100 : Int)].contains letter)) = true)) then
      throw ((Gen.engine.CreateError.illegal (α := α)) "Invalid value for axis")
  | _ =>
    pure ()
  let t'1 ← (Gen.engine.earth_from_params (α := α)) params
  let earth := t'1
  let t'2 ← Gen.engine.Params.radians (α := α) params "lon_0"
  let lam0 := t'2.getD (0.0 : α)
  let t'3 ← Gen.engine.Params.radians (α := α) params "lat_0"
  let phi0 := t'3.getD (0.0 : α)
  if (Num.abs phi0) > (Rs.fracPi2 : α) then
    throw (Gen.engine.CreateError.IllegalValue "lat_0")
  let mut t'4 : α := default
  if (Gen.engine.Params.flag (α := α) params "k_0") = true then
    let t'5 ← Gen.engine.Params.number (α := α) params "k_0"
    t'4 := t'5.getD (1.0 : α)
  else
    if (Gen.engine.Params.flag (α := α) params "k") = true then
      let t'6 ← Gen.engine.Params.number (α := α) params "k"
      t'4 := t'6.getD (1.0 : α)
    else
      t'4 := (1.0 : α)
  let k0 := t'4
  if k0 ≤ (0.0 : α) then
    throw (Gen.engine.CreateError.IllegalValue "k_0")
  let t'7 ← (Gen.engine.linear_unit (α := α)) params "units" "to_meter"
  let to_meter := t'7
  let mut t'8 : (α × α) := default
  if ((Gen.engine.Params.flag (α := α) params "vunits") = true) ∨ ((Gen.engine.Params.flag (α := α) params "vto_meter") = true) then
    let t'9 ← (Gen.engine.linear_unit (α := α)) params "vunits" "vto_meter"
    let v := t'9
    t'8 := (v, (1.0 : α) / v)
  else
    t'8 := (to_meter, (1.0 : α) / to_meter)
  let (vto_meter, vfr_meter) := t'8
  let t'10 ← (Gen.engine.prime_meridian (α := α)) params
  let from_greenwich := t'10
  let t'11 ← (Gen.engine.spherify (α := α)) params earth
  let earth'12 := t'11
  let factor_es := if ((Gen.projections.forces_sphere_factors (α := α)) ((Gen.engine.Params.text (α := α) params "proj").getD "")) = true then (0.0 : α) else (Gen.ellipsoid.Ellipsoid.es' (α := α) earth'12)
  let mut t'13 : (Option α) := default
  if (Gen.engine.Params.flag (α := α) params "lon_wrap") = true then
    let t'14 ← Gen.engine.Params.radians (α := α) params "lon_wrap"
    let center := t'14.getD (0.0 : α)
    if ¬ ((Num.abs center) < ((20.0 : α) * (Num.pi : α))) then
      throw ((Gen.engine.CreateError.illegal (α := α)) "Invalid value for lon_wrap")
    t'13 := some center
  else
    t'13 := none
  let lon_wrap := t'13
  let t'15 ← Gen.engine.Params.number (α := α) params "x_0"
  let t'16 ← Gen.engine.Params.number (α := α) params "y_0"
  let t'17 ← Gen.engine.Params.number (α := α) params "z_0"
  return ({ earth := earth'12, factor_es := factor_es, factor_one_es := Gen.ellipsoid.Ellipsoid.one_es (α := α) earth'12, lam0 := lam0, phi0 := phi0, x0 := t'15.getD (0.0 : α), y0 := t'16.getD (0.0 : α), z0 := t'17.getD (0.0 : α), k0 := k0, to_meter := to_meter, fr_meter := (1.0 : α) / to_meter, vto_meter := vto_meter, vfr_meter := vfr_meter, over := Gen.engine.Params.is_on (α := α) params "over", geoc := (Gen.engine.Params.is_on (α := α) params "geoc") && (decide (¬ Num.eq factor_es (0.0 : α))), from_greenwich := from_greenwich, lon_wrap := lon_wrap, prepare := Gen.engine.Prepare.Run } : (Gen.engine.Frame α))

structure Gen.engine.PipeStep (α : Type) where
  name : String
  inverted : Bool
  omit_fwd : Bool
  omit_inv : Bool
  inner : (Gen.engine.Step α)
deriving Inhabited

@[nospecialize] def Gen.engine.Step.affine' {α : Type} [Num α] (self : (Gen.engine.Step α)) (inverse : Bool) : (Option (Gen.engine.plan.Affine α)) :=
  (let _ := inverse; none)

@[nospecialize] def Gen.engine.Step.angular_input_forward' {α : Type} [Num α] (self : (Gen.engine.Step α)) : Bool :=
  decide (self.input_kind = Gen.engine.IoKind.Angular)

@[nospecialize] def Gen.engine.Step.angular_output_forward' {α : Type} [Num α] (self : (Gen.engine.Step α)) : Bool :=
  decide (self.output_kind = Gen.engine.IoKind.Angular)

@[nospecialize] def Gen.engine.Step.computes_height' {α : Type} [Num α] (self : (Gen.engine.Step α)) : Bool :=
  false

@[nospecialize] def Gen.engine.Step.degree_input_forward' {α : Type} [Num α] (self : (Gen.engine.Step α)) : Bool :=
  decide (self.input_kind = Gen.engine.IoKind.Degrees)

@[nospecialize] def Gen.engine.Step.degree_output_forward' {α : Type} [Num α] (self : (Gen.engine.Step α)) : Bool :=
  decide (self.output_kind = Gen.engine.IoKind.Degrees)

@[nospecialize] def Gen.engine.Step.forward_batch' {α : Type} [Num α] (self : (Gen.engine.Step α)) (coords : (Array (Gen.engine.Coord α))) (failed : (Array (Option Gen.engine.TransformError))) : ((Array (Gen.engine.Coord α)) × (Array (Option Gen.engine.TransformError))) := Id.run do
  let mut coords := coords
  let mut failed := failed
  for t'2 in Rs.rangeI 0 (Rs.imin (Int.ofNat coords.size) (Int.ofNat failed.size)) do
    let t'5 := t'2
    let t'8 := t'2
    if (Rs.idx failed t'8).isNone = true then
      match self.forward (Rs.idx coords t'5) with
      | .ok out =>
        coords := Rs.setIdx coords t'5 out
      | .error error =>
        failed := Rs.setIdx failed t'8 (some error)
  return (coords, failed)

@[nospecialize] def Gen.engine.Step.forward_in_pipeline' {α : Type} [Num α] (self : (Gen.engine.Step α)) (coord : (Gen.engine.Coord α)) (stack : (Gen.engine.PipelineStack α)) : (Except Gen.engine.TransformError ((Gen.engine.Coord α) × (Gen.engine.PipelineStack α))) := do
  let mut stack := stack
  let t'1 ← self.forward coord
  return (t'1, stack)

@[nospecialize] def Gen.engine.Step.inverse_batch' {α : Type} [Num α] (self : (Gen.engine.Step α)) (coords : (Array (Gen.engine.Coord α))) (failed : (Array (Option Gen.engine.TransformError))) : ((Array (Gen.engine.Coord α)) × (Array (Option Gen.engine.TransformError))) := Id.run do
  let mut coords := coords
  let mut failed := failed
  for t'2 in Rs.rangeI 0 (Rs.imin (Int.ofNat coords.size) (Int.ofNat failed.size)) do
    let t'5 := t'2
    let t'8 := t'2
    if (Rs.idx failed t'8).isNone = true then
      match self.inverse (Rs.idx coords t'5) with
      | .ok out =>
        coords := Rs.setIdx coords t'5 out
      | .error error =>
        failed := Rs.setIdx failed t'8 (some error)
  return (coords, failed)

@[nospecialize] def Gen.engine.Step.inverse_in_pipeline' {α : Type} [Num α] (self : (Gen.engine.Step α)) (coord : (Gen.engine.Coord α)) (stack : (Gen.engine.PipelineStack α)) : (Except Gen.engine.TransformError ((Gen.engine.Coord α) × (Gen.engine.PipelineStack α))) := do
  let mut stack := stack
  let t'1 ← self.inverse coord
  return (t'1, stack)

@[nospecialize] def Gen.engine.Step.needs_pipeline_stack' {α : Type} [Num α] (self : (Gen.engine.Step α)) : Bool :=
  false

@[nospecialize] def Gen.engine.Step.output_to_metre' {α : Type} [Num α] (self : (Gen.engine.Step α)) : α :=
  (1.0 : α)

@[nospecialize] def Gen.engine.Step.stack_op' {α : Type} [Num α] (self : (Gen.engine.Step α)) (inverse : Bool) : (Option Gen.engine.plan.StackOp) :=
  (let _ := inverse; none)

@[nospecialize] def Gen.engine.Step.unit_projection' {α : Type} [Num α] (self : (Gen.engine.Step α)) : (Option (Gen.engine.UnitProjection α)) :=
  none

structure Gen.engine.Built (α : Type) where
  name : String
  keys : (Array String)
  build : (Gen.engine.Params → (Gen.engine.Frame α) → (Except Gen.engine.CreateError (Gen.engine.Step α)))
deriving Inhabited

@[nospecialize] def Gen.engine.Step.lower_gpu' {α : Type} [Num α] (self : (Gen.engine.Step α)) (way : Gen.proj.Direction) (program : (Gen.gpu.program.GpuProgram α)) : (Bool × (Gen.gpu.program.GpuProgram α)) := Id.run do
  let mut program := program
  return (false, program)

@[nospecialize] def Gen.engine.Step.pipeline_failure' {α : Type} [Num α] (self : (Gen.engine.Step α)) (u_coord : (Gen.engine.Coord α)) (u_inverse_chain : Bool) : (Option (Option String)) :=
  none

@[nospecialize] def Gen.engine.CartStep.toStep {α : Type} [Num α] (self : (Gen.engine.CartStep α)) : (Gen.engine.Step α) :=
  let base : (Gen.engine.Step α) := { (default : (Gen.engine.Step α)) with forward := Gen.engine.CartStep.forward (α := α) self, inverse := Gen.engine.CartStep.inverse (α := α) self, input_kind := Gen.engine.CartStep.input_kind (α := α) self, output_kind := Gen.engine.CartStep.output_kind (α := α) self, distance_ellipsoid := Gen.engine.CartStep.distance_ellipsoid (α := α) self, unit_projection := Gen.engine.CartStep.unit_projection (α := α) self, computes_height := Gen.engine.CartStep.computes_height (α := α) self }
  { base with angular_input_forward := Gen.engine.Step.angular_input_forward' (α := α) base, angular_output_forward := Gen.engine.Step.angular_output_forward' (α := α) base, degree_input_forward := Gen.engine.Step.degree_input_forward' (α := α) base, degree_output_forward := Gen.engine.Step.degree_output_forward' (α := α) base, pipeline_failure := Gen.engine.Step.pipeline_failure' (α := α) base, output_to_metre := Gen.engine.Step.output_to_metre' (α := α) base, needs_pipeline_stack := Gen.engine.Step.needs_pipeline_stack' (α := α) base, affine := Gen.engine.Step.affine' (α := α) base, stack_op := Gen.engine.Step.stack_op' (α := α) base, lower_gpu := Gen.engine.Step.lower_gpu' (α := α) base, forward_in_pipeline := Gen.engine.Step.forward_in_pipeline' (α := α) base, inverse_in_pipeline := Gen.engine.Step.inverse_in_pipeline' (α := α) base, forward_batch := Gen.engine.Step.forward_batch' (α := α) base, inverse_batch := Gen.engine.Step.inverse_batch' (α := α) base }

@[nospecialize] def Gen.engine.build_cart {α : Type} [Num α] (u_params : Gen.engine.Params) (frame : (Gen.engine.Frame α)) : (Except Gen.engine.CreateError (Gen.engine.Step α)) :=
  .ok (Gen.engine.CartStep.toStep (α := α) ({ frame := frame } : (Gen.engine.CartStep α)))

structure Gen.engine.Kernel (α : Type) where
  forward : (α → α → (Except Gen.engine.TransformError (α × α)))
  inverse : (α → α → (Except Gen.engine.TransformError (α × α)))
  gpu_kernel : (Gen.proj.Direction → (Option (Gen.gpu.program.GpuOp α)))
deriving Inhabited

structure Gen.engine.Classic (α : Type) where
  frame : (Gen.engine.Frame α)
  kernel : (Gen.engine.Kernel α)
  batch : (Option (Gen.engine.ProjectedBatch α))
deriving Inhabited

@[nospecialize] def Gen.engine.Classic.new {α : Type} [Num α] (frame : (Gen.engine.Frame α)) (kernel : (Gen.engine.Kernel α)) : (Gen.engine.Classic α) :=
  ({ frame := frame, kernel := kernel, batch := none } : (Gen.engine.Classic α))

@[nospecialize] def Gen.engine.Classic.distance_ellipsoid {α : Type} [Num α] (self : (Gen.engine.Classic α)) : (α × α) :=
  (Gen.ellipsoid.Ellipsoid.a' (α := α) self.frame.earth, Gen.ellipsoid.Ellipsoid.es' (α := α) self.frame.earth)

@[nospecialize] def Gen.engine.Classic.forward {α : Type} [Num α] (self : (Gen.engine.Classic α)) (coord : (Gen.engine.Coord α)) : (Except Gen.engine.TransformError (Gen.engine.Coord α)) := do
  if ((Num.isNan coord.x) = true) ∨ ((Num.isNan coord.y) = true) then
    return ({ x := (Num.nan : α), y := (Num.nan : α), z := coord.z, t := coord.t } : (Gen.engine.Coord α))
  let t'1 ← (Gen.engine.refuse_infinite (α := α)) coord
  let t'2 ← (Gen.engine.prepare_forward (α := α)) self.frame coord.x coord.y
  let (lam, phi) := t'2
  let t'3 ← self.kernel.forward lam phi
  let (x, y) := t'3
  return ({ x := self.frame.fr_meter * (((Gen.ellipsoid.Ellipsoid.a' (α := α) self.frame.earth) * x) + self.frame.x0), y := self.frame.fr_meter * (((Gen.ellipsoid.Ellipsoid.a' (α := α) self.frame.earth) * y) + self.frame.y0), z := self.frame.vfr_meter * (coord.z + self.frame.z0), t := coord.t } : (Gen.engine.Coord α))

@[nospecialize] def Gen.engine.Classic.input_kind {α : Type} [Num α] (self : (Gen.engine.Classic α)) : Gen.engine.IoKind :=
  Gen.engine.IoKind.Angular

@[nospecialize] def Gen.engine.Classic.inverse {α : Type} [Num α] (self : (Gen.engine.Classic α)) (coord : (Gen.engine.Coord α)) : (Except Gen.engine.TransformError (Gen.engine.Coord α)) := do
  if ((Num.isNan coord.x) = true) ∨ ((Num.isNan coord.y) = true) then
    return ({ x := (Num.nan : α), y := (Num.nan : α), z := coord.z, t := coord.t } : (Gen.engine.Coord α))
  let t'1 ← (Gen.engine.refuse_infinite (α := α)) coord
  let x := ((self.frame.to_meter * coord.x) - self.frame.x0) * (Gen.ellipsoid.Ellipsoid.ra' (α := α) self.frame.earth)
  let y := ((self.frame.to_meter * coord.y) - self.frame.y0) * (Gen.ellipsoid.Ellipsoid.ra' (α := α) self.frame.earth)
  let t'2 ← self.kernel.inverse x y
  let (lam, phi) := t'2
  let mut lam := lam
  let mut phi := phi
  lam := (lam + self.frame.from_greenwich) + self.frame.lam0
  if ¬ (self.frame.over = true) then
    lam := (Gen.angle.adjlon (α := α)) lam
  if self.frame.geoc = true then
    phi := (Gen.engine.geographic_to_geocentric (α := α)) phi self.frame.factor_one_es
  return ({ x := lam, y := phi, z := (self.frame.vto_meter * coord.z) - self.frame.z0, t := coord.t } : (Gen.engine.Coord α))

@[nospecialize] def Gen.engine.Classic.lower_gpu {α : Type} [Num α] (self : (Gen.engine.Classic α)) (way : Gen.proj.Direction) (program : (Gen.gpu.program.GpuProgram α)) : (Bool × (Gen.gpu.program.GpuProgram α)) := Id.run do
  let mut program := program
  let frame := self.frame
  if (frame.over = true) ∨ (frame.geoc = true) then
    return (false, program)
  let some kernel := self.kernel.gpu_kernel way
    | return (false, program)
  let offset := frame.from_greenwich + frame.lam0
  if way = Gen.proj.Direction.Inverse then
    let t'2 := Gen.gpu.program.GpuProgram.push (α := α) program ((Gen.gpu.program.GpuOp.new (α := α)) Gen.gpu.program.Opcode.PrepInv #[frame.to_meter, frame.x0, frame.y0, Gen.ellipsoid.Ellipsoid.ra' (α := α) frame.earth])
    program := t'2
    let t'4 := Gen.gpu.program.GpuProgram.push (α := α) program kernel
    program := t'4
    let t'6 := Gen.gpu.program.GpuProgram.push (α := α) program ((Gen.gpu.program.GpuOp.new (α := α)) Gen.gpu.program.Opcode.FinishInv #[offset])
    program := t'6
  else
    let t'8 := Gen.gpu.program.GpuProgram.push (α := α) program ((Gen.gpu.program.GpuOp.new (α := α)) Gen.gpu.program.Opcode.PrepFwd #[offset])
    program := t'8
    let t'10 := Gen.gpu.program.GpuProgram.push (α := α) program kernel
    program := t'10
    let t'12 := Gen.gpu.program.GpuProgram.push (α := α) program ((Gen.gpu.program.GpuOp.new (α := α)) Gen.gpu.program.Opcode.FinishFwd #[frame.fr_meter * (Gen.ellipsoid.Ellipsoid.a' (α := α) frame.earth), frame.fr_meter * frame.x0, frame.fr_meter * frame.y0])
    program := t'12
  return (true, program)

@[nospecialize] def Gen.engine.Classic.output_kind {α : Type} [Num α] (self : (Gen.engine.Classic α)) : Gen.engine.IoKind :=
  Gen.engine.IoKind.Projected

@[nospecialize] def Gen.engine.Classic.output_to_metre {α : Type} [Num α] (self : (Gen.engine.Classic α)) : α :=
  self.frame.to_meter

@[nospecialize] def Gen.engine.Classic.lam0 {α : Type} [Num α] (self : (Gen.engine.Classic α)) : α :=
  self.frame.lam0

@[nospecialize] def Gen.engine.Classic.unit_forward {α : Type} [Num α] (self : (Gen.engine.Classic α)) (lam : α) (phi : α) : (Except Gen.engine.TransformError (α × α)) :=
  self.kernel.forward lam phi

@[nospecialize] def Gen.engine.Classic.unit_inverse {α : Type} [Num α] (self : (Gen.engine.Classic α)) (x : α) (y : α) : (Except Gen.engine.TransformError (α × α)) :=
  self.kernel.inverse x y

@[nospecialize] def Gen.engine.Classic.toUnitForward {α : Type} [Num α] (self : (Gen.engine.Classic α)) : (Gen.engine.UnitForward α) :=
  let base : (Gen.engine.UnitForward α) := { (default : (Gen.engine.UnitForward α)) with lam0 := Gen.engine.Classic.lam0 (α := α) self, unit_forward := Gen.engine.Classic.unit_forward (α := α) self, unit_inverse := Gen.engine.Classic.unit_inverse (α := α) self }
  base

@[nospecialize] def Gen.engine.Classic.unit_projection {α : Type} [Num α] (self : (Gen.engine.Classic α)) : (Option (Gen.engine.UnitProjection α)) :=
  some ({ frame := self.frame, forward := Gen.engine.Classic.toUnitForward (α := α) self } : (Gen.engine.UnitProjection α))

@[nospecialize] def Gen.engine.Classic.toStep {α : Type} [Num α] (self : (Gen.engine.Classic α)) : (Gen.engine.Step α) :=
  let base : (Gen.engine.Step α) := { (default : (Gen.engine.Step α)) with forward := Gen.engine.Classic.forward (α := α) self, inverse := Gen.engine.Classic.inverse (α := α) self, input_kind := Gen.engine.Classic.input_kind (α := α) self, output_kind := Gen.engine.Classic.output_kind (α := α) self, distance_ellipsoid := Gen.engine.Classic.distance_ellipsoid (α := α) self, output_to_metre := Gen.engine.Classic.output_to_metre (α := α) self, unit_projection := Gen.engine.Classic.unit_projection (α := α) self, lower_gpu := Gen.engine.Classic.lower_gpu (α := α) self }
  { base with angular_input_forward := Gen.engine.Step.angular_input_forward' (α := α) base, angular_output_forward := Gen.engine.Step.angular_output_forward' (α := α) base, degree_input_forward := Gen.engine.Step.degree_input_forward' (α := α) base, degree_output_forward := Gen.engine.Step.degree_output_forward' (α := α) base, pipeline_failure := Gen.engine.Step.pipeline_failure' (α := α) base, computes_height := Gen.engine.Step.computes_height' (α := α) base, needs_pipeline_stack := Gen.engine.Step.needs_pipeline_stack' (α := α) base, affine := Gen.engine.Step.affine' (α := α) base, stack_op := Gen.engine.Step.stack_op' (α := α) base, forward_in_pipeline := Gen.engine.Step.forward_in_pipeline' (α := α) base, inverse_in_pipeline := Gen.engine.Step.inverse_in_pipeline' (α := α) base, forward_batch := Gen.engine.Step.forward_batch' (α := α) base, inverse_batch := Gen.engine.Step.inverse_batch' (α := α) base }

structure Gen.engine.TmercBatch (α : Type) where
  f0 : (Gen.tmerc.Tmerc α)
deriving Inhabited

@[nospecialize] def Gen.engine.GeocentIdentity.toStep {α : Type} [Num α] (self : (Gen.engine.GeocentIdentity α)) : (Gen.engine.Step α) :=
  let base : (Gen.engine.Step α) := { (default : (Gen.engine.Step α)) with forward := Gen.engine.GeocentIdentity.forward (α := α) self, inverse := Gen.engine.GeocentIdentity.inverse (α := α) self, input_kind := Gen.engine.GeocentIdentity.input_kind (α := α) self, output_kind := Gen.engine.GeocentIdentity.output_kind (α := α) self, distance_ellipsoid := Gen.engine.GeocentIdentity.distance_ellipsoid (α := α) self, unit_projection := Gen.engine.GeocentIdentity.unit_projection (α := α) self }
  { base with angular_input_forward := Gen.engine.Step.angular_input_forward' (α := α) base, angular_output_forward := Gen.engine.Step.angular_output_forward' (α := α) base, degree_input_forward := Gen.engine.Step.degree_input_forward' (α := α) base, degree_output_forward := Gen.engine.Step.degree_output_forward' (α := α) base, pipeline_failure := Gen.engine.Step.pipeline_failure' (α := α) base, output_to_metre := Gen.engine.Step.output_to_metre' (α := α) base, computes_height := Gen.engine.Step.computes_height' (α := α) base, needs_pipeline_stack := Gen.engine.Step.needs_pipeline_stack' (α := α) base, affine := Gen.engine.Step.affine' (α := α) base, stack_op := Gen.engine.Step.stack_op' (α := α) base, lower_gpu := Gen.engine.Step.lower_gpu' (α := α) base, forward_in_pipeline := Gen.engine.Step.forward_in_pipeline' (α := α) base, inverse_in_pipeline := Gen.engine.Step.inverse_in_pipeline' (α := α) base, forward_batch := Gen.engine.Step.forward_batch' (α := α) base, inverse_batch := Gen.engine.Step.inverse_batch' (α := α) base }

@[nospecialize] def Gen.engine.build_geocent {α : Type} [Num α] (params : Gen.engine.Params) (frame : (Gen.engine.Frame α)) : (Except Gen.engine.CreateError (Gen.engine.Step α)) := do
  if (Gen.engine.Params.flag (α := α) params "break_cs2cs_recursion") = true then
    return Gen.engine.GeocentIdentity.toStep (α := α) ({ frame := frame } : (Gen.engine.GeocentIdentity α))
  (Gen.engine.build_cart (α := α)) params frame

@[nospecialize] def Gen.engine.classic_step {α : Type} [Num α] (frame : (Gen.engine.Frame α)) (kernel : (Gen.engine.Kernel α)) : (Gen.engine.Step α) :=
  Gen.engine.Classic.toStep (α := α) ((Gen.engine.Classic.new (α := α)) frame kernel)

structure Gen.engine.LccBatch (α : Type) where
  f0 : (Gen.lcc.Lcc α)
deriving Inhabited

@[nospecialize] def Gen.engine.LongLat.toStep {α : Type} [Num α] (self : (Gen.engine.LongLat α)) : (Gen.engine.Step α) :=
  let base : (Gen.engine.Step α) := { (default : (Gen.engine.Step α)) with forward := Gen.engine.LongLat.forward (α := α) self, inverse := Gen.engine.LongLat.inverse (α := α) self, input_kind := Gen.engine.LongLat.input_kind (α := α) self, output_kind := Gen.engine.LongLat.output_kind (α := α) self, distance_ellipsoid := Gen.engine.LongLat.distance_ellipsoid (α := α) self }
  { base with angular_input_forward := Gen.engine.Step.angular_input_forward' (α := α) base, angular_output_forward := Gen.engine.Step.angular_output_forward' (α := α) base, degree_input_forward := Gen.engine.Step.degree_input_forward' (α := α) base, degree_output_forward := Gen.engine.Step.degree_output_forward' (α := α) base, pipeline_failure := Gen.engine.Step.pipeline_failure' (α := α) base, output_to_metre := Gen.engine.Step.output_to_metre' (α := α) base, unit_projection := Gen.engine.Step.unit_projection' (α := α) base, computes_height := Gen.engine.Step.computes_height' (α := α) base, needs_pipeline_stack := Gen.engine.Step.needs_pipeline_stack' (α := α) base, affine := Gen.engine.Step.affine' (α := α) base, stack_op := Gen.engine.Step.stack_op' (α := α) base, lower_gpu := Gen.engine.Step.lower_gpu' (α := α) base, forward_in_pipeline := Gen.engine.Step.forward_in_pipeline' (α := α) base, inverse_in_pipeline := Gen.engine.Step.inverse_in_pipeline' (α := α) base, forward_batch := Gen.engine.Step.forward_batch' (α := α) base, inverse_batch := Gen.engine.Step.inverse_batch' (α := α) base }

@[nospecialize] def Gen.engine.build_longlat {α : Type} [Num α] (u_params : Gen.engine.Params) (frame : (Gen.engine.Frame α)) : (Except Gen.engine.CreateError (Gen.engine.Step α)) :=
  .ok (Gen.engine.LongLat.toStep (α := α) ({ frame := frame } : (Gen.engine.LongLat α)))

@[nospecialize] def Gen.engine.approx_from_degrees {α : Type} [Num α] (frame : (Gen.engine.Frame α)) (lon0_deg : α) (lat0_deg : α) (k0 : α) (x0 : α) (y0 : α) : (Except Gen.engine.CreateError (Gen.tmerc_approx.ApproxTmerc α)) :=
  Except.mapError (fun (_ : Gen.error.ProjectionError) => Gen.engine.CreateError.IllegalValue "tmerc") ((Gen.tmerc_approx.ApproxTmerc.try_new (α := α)) frame.earth lon0_deg lat0_deg k0 x0 y0)

@[nospecialize] def Gen.engine.Kernel.gpu_kernel' {α : Type} [Num α] (self : (Gen.engine.Kernel α)) (way : Gen.proj.Direction) : (Option (Gen.gpu.program.GpuOp α)) :=
  (let _ := way; none)

@[nospecialize] def Gen.engine.exact_from_frame {α : Type} [Num α] (frame : (Gen.engine.Frame α)) : (Except Gen.engine.CreateError (Gen.tmerc.Tmerc α)) :=
  Except.mapError (fun (_ : Gen.error.ProjectionError) => Gen.engine.CreateError.IllegalValue "tmerc") ((Gen.tmerc.Tmerc.try_new (α := α)) frame.earth (Rs.toDegrees frame.lam0) (Rs.toDegrees frame.phi0) frame.k0 frame.x0 frame.y0)

@[nospecialize] def Gen.engine.NativeProjected.toStep {α : Type} [Num α] (self : (Gen.engine.NativeProjected α)) : (Gen.engine.Step α) :=
  let base : (Gen.engine.Step α) := { (default : (Gen.engine.Step α)) with forward := Gen.engine.NativeProjected.forward (α := α) self, inverse := Gen.engine.NativeProjected.inverse (α := α) self, input_kind := Gen.engine.NativeProjected.input_kind (α := α) self, output_kind := Gen.engine.NativeProjected.output_kind (α := α) self, distance_ellipsoid := Gen.engine.NativeProjected.distance_ellipsoid (α := α) self, output_to_metre := Gen.engine.NativeProjected.output_to_metre (α := α) self }
  { base with angular_input_forward := Gen.engine.Step.angular_input_forward' (α := α) base, angular_output_forward := Gen.engine.Step.angular_output_forward' (α := α) base, degree_input_forward := Gen.engine.Step.degree_input_forward' (α := α) base, degree_output_forward := Gen.engine.Step.degree_output_forward' (α := α) base, pipeline_failure := Gen.engine.Step.pipeline_failure' (α := α) base, unit_projection := Gen.engine.Step.unit_projection' (α := α) base, computes_height := Gen.engine.Step.computes_height' (α := α) base, needs_pipeline_stack := Gen.engine.Step.needs_pipeline_stack' (α := α) base, affine := Gen.engine.Step.affine' (α := α) base, stack_op := Gen.engine.Step.stack_op' (α := α) base, lower_gpu := Gen.engine.Step.lower_gpu' (α := α) base, forward_in_pipeline := Gen.engine.Step.forward_in_pipeline' (α := α) base, inverse_in_pipeline := Gen.engine.Step.inverse_in_pipeline' (α := α) base, forward_batch := Gen.engine.Step.forward_batch' (α := α) base, inverse_batch := Gen.engine.Step.inverse_batch' (α := α) base }

@[nospecialize] def Gen.engine.native_auto {α : Type} [Num α] (frame : (Gen.engine.Frame α)) (exact' : (Gen.tmerc.Tmerc α)) (approx : (Gen.tmerc_approx.ApproxTmerc α)) (lam0 : α) (x0 : α) (y0 : α) (ra : α) : (Gen.engine.Step α) :=
  (let inverse_exact := exact'; Gen.engine.NativeProjected.toStep (α := α) ((Gen.engine.NativeProjected.new (α := α)) frame (fun (lon : α) (lat : α) => (let lam := (Gen.angle.adjlon (α := α)) (((Gen.angle.adjlon (α := α)) lon) - lam0); if (Num.abs lam) > (Rs.toRadians (3.0 : α)) then (Gen.tmerc.Tmerc.forward_rad (α := α) exact' lon lat) else (Gen.tmerc_approx.ApproxTmerc.forward (α := α) approx lon lat))) (fun (xy : (Gen.coord.Projected α)) => (let x := (xy.east - x0) * ra; let y := (xy.north - y0) * ra; if (Num.abs x) > ((0.053 : α) - (((0.022 : α) * y) * y)) then (Gen.tmerc.Tmerc.inverse (α := α) inverse_exact xy) else (Gen.tmerc_approx.ApproxTmerc.inverse (α := α) approx xy)))))

@[nospecialize] def Gen.engine.sphere_tmerc_step {α : Type} [Num α] (frame : (Gen.engine.Frame α)) : (Gen.engine.Step α) :=
  (let sphere := ({ a := Gen.ellipsoid.Ellipsoid.a' (α := α) frame.earth, k0 := frame.k0, lam0 := frame.lam0, phi0 := frame.phi0, x0 := frame.x0, y0 := frame.y0 } : (Gen.engine.SphereTmerc α)); let inverse := sphere; Gen.engine.NativeProjected.toStep (α := α) ((Gen.engine.NativeProjected.new (α := α)) frame (fun (lon : α) (lat : α) => (Gen.engine.sphere_tmerc_forward (α := α)) sphere lon lat) (fun (xy : (Gen.coord.Projected α)) => (Gen.engine.sphere_tmerc_inverse (α := α)) inverse xy)))

@[nospecialize] def Gen.engine.classic_step_batch {α : Type} [Num α] (frame : (Gen.engine.Frame α)) (kernel : (Gen.engine.Kernel α)) (batch : (Gen.engine.ProjectedBatch α)) : (Gen.engine.Step α) :=
  Gen.engine.Classic.toStep (α := α) ((Gen.engine.Classic.new (α := α)) frame kernel)

@[nospecialize] def Gen.engine.kind_in {α : Type} [Num α] (inverted : Bool) (step : (Gen.engine.Step α)) : Gen.engine.IoKind :=
  if inverted = true then step.output_kind else step.input_kind

@[nospecialize] def Gen.engine.kind_out {α : Type} [Num α] (inverted : Bool) (step : (Gen.engine.Step α)) : Gen.engine.IoKind :=
  if inverted = true then step.input_kind else step.output_kind

@[nospecialize] def Gen.engine.step_kinds {α : Type} [Num α] (steps : (Array (Gen.engine.PipeStep α))) : (Array (Gen.engine.IoKind × Gen.engine.IoKind)) := Id.run do
  let UNKNOWN : (Gen.engine.IoKind × Gen.engine.IoKind) := (Gen.engine.IoKind.Any, Gen.engine.IoKind.Any)
  let mut kinds := steps.map (fun (step : (Gen.engine.PipeStep α)) => (let inner := step.inner; ((Gen.engine.kind_in (α := α)) step.inverted inner, (Gen.engine.kind_out (α := α)) step.inverted inner)))
  for index in (Rs.rangeI (1 : Int) (Int.ofNat kinds.size)).reverse do
    if (Rs.idx kinds (index - (1 : Int))) = UNKNOWN then
      kinds := Rs.setIdx kinds (index - (1 : Int)) ((Rs.idx kinds index).1, (Rs.idx kinds index).1)
  for index in Rs.rangeI (1 : Int) (Int.ofNat kinds.size) do
    if (Rs.idx kinds index) = UNKNOWN then
      kinds := Rs.setIdx kinds index ((Rs.idx kinds (index - (1 : Int))).2, (Rs.idx kinds (index - (1 : Int))).2)
  return kinds

@[nospecialize] def Gen.engine.Classic.with_batch {α : Type} [Num α] (self : (Gen.engine.Classic α)) (batch : (Gen.engine.ProjectedBatch α)) : (Gen.engine.Classic α) := Id.run do
  let mut self := self
  if ¬ (self.frame.over = true) then
    self := ({ self with batch := some batch } : (Gen.engine.Classic α))
  return self

structure Gen.engine.MercBatch (α : Type) where
  f0 : (Gen.merc.Mercator α)
deriving Inhabited

end ProjModel
