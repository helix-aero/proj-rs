-- Written by formal/extract from src/projections/axisswap.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.engine.s00
import ProjModel.Gen.engine.s01
import ProjModel.Gen.errno
import ProjModel.Gen.projections.axisswap.s00
import ProjModel.Gen.projections.axisswap.s01

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.projections.axisswap.AxisSwap.toStep {α : Type} [Num α] (self : (Gen.projections.axisswap.AxisSwap α)) : (Gen.engine.Step α) :=
  let base : (Gen.engine.Step α) := { (default : (Gen.engine.Step α)) with forward := Gen.projections.axisswap.AxisSwap.forward (α := α) self, inverse := Gen.projections.axisswap.AxisSwap.inverse (α := α) self, input_kind := Gen.projections.axisswap.AxisSwap.input_kind (α := α) self, output_kind := Gen.projections.axisswap.AxisSwap.output_kind (α := α) self, distance_ellipsoid := Gen.projections.axisswap.AxisSwap.distance_ellipsoid (α := α) self, affine := Gen.projections.axisswap.AxisSwap.affine (α := α) self }
  { base with angular_input_forward := Gen.engine.Step.angular_input_forward' (α := α) base, angular_output_forward := Gen.engine.Step.angular_output_forward' (α := α) base, degree_input_forward := Gen.engine.Step.degree_input_forward' (α := α) base, degree_output_forward := Gen.engine.Step.degree_output_forward' (α := α) base, pipeline_failure := Gen.engine.Step.pipeline_failure' (α := α) base, output_to_metre := Gen.engine.Step.output_to_metre' (α := α) base, unit_projection := Gen.engine.Step.unit_projection' (α := α) base, computes_height := Gen.engine.Step.computes_height' (α := α) base, needs_pipeline_stack := Gen.engine.Step.needs_pipeline_stack' (α := α) base, stack_op := Gen.engine.Step.stack_op' (α := α) base, lower_gpu := Gen.engine.Step.lower_gpu' (α := α) base, forward_in_pipeline := Gen.engine.Step.forward_in_pipeline' (α := α) base, inverse_in_pipeline := Gen.engine.Step.inverse_in_pipeline' (α := α) base, forward_batch := Gen.engine.Step.forward_batch' (α := α) base, inverse_batch := Gen.engine.Step.inverse_batch' (α := α) base }

@[nospecialize] def Gen.projections.axisswap.build {α : Type} [Num α] (name : String) (params : Gen.engine.Params) (u_frame : (Gen.engine.Frame α)) : (Except Gen.engine.CreateError (Option (Gen.engine.Step α))) := do
  if name ≠ "axisswap" then
    return none
  let has_order := Gen.engine.Params.flag (α := α) params "order"
  let has_axis := Gen.engine.Params.flag (α := α) params "axis"
  if has_order = has_axis then
    throw ((Gen.engine.CreateError.rejected (α := α)) (Gen.errno.PROJ_ERR_INVALID_OP_MUTUALLY_EXCLUSIVE_ARGS (α := α) : Int) "must provide EITHER 'order' OR 'axis' parameter.")
  let bad_order := fun (_ : Unit) => (Gen.engine.CreateError.illegal (α := α)) "axisswap: bad axis order"
  let mut axis := #[(4 : Int), (5 : Int), (6 : Int), (7 : Int)]
  let mut sign := #[(1.0 : α), (1.0 : α), (1.0 : α), (1.0 : α)]
  let mut t'1 : Int := default
  if has_order = true then
    let order := (Gen.engine.Params.text (α := α) params "order").getD ""
    match (Rs.bytes order).find? (fun (byte : Int) => !(#[(49 : Int), (50 : Int), (51 : Int), (52 : Int), (45 : Int), (44 : Int)].contains byte)) with
    | some byte =>
      throw ((Gen.engine.CreateError.illegal (α := α)) ("unknown axis '" ++ (String.singleton (Char.ofNat byte.toNat)) ++ "'"))
    | _ =>
      pure ()
    let mut pieces := Rs.split order (Rs.pChar ',')
    if (order.isEmpty = true) ∨ ((Rs.endsWith order (Rs.pChar ',')) = true) then
      let t'2 := pieces.back?
      pieces := pieces.pop
    let mut count := (0 : Int)
    for piece in pieces do
      if count = (4 : Int) then
        break
      let (side, digits) := match Rs.stripPrefix piece (Rs.pChar '-') with | some rest => ((-1.0 : α), rest) | none => ((1.0 : α), piece)
      let digits'3 := (Rs.getO (Rs.split digits (Rs.pChar '-')) 0).getD ""
      let number := (Rs.parseInt (-(2 ^ 31)) (2 ^ 31 - 1) digits'3).toOption.getD (0 : Int)
      let mut t'4 : Int := default
      match Int.ofNat number.natAbs with
      | 1 =>
        t'4 := (0 : Int)
      | 2 =>
        t'4 := (1 : Int)
      | 3 =>
        t'4 := (2 : Int)
      | 4 =>
        t'4 := (3 : Int)
      | other =>
        throw ((Gen.engine.CreateError.illegal (α := α)) ("invalid axis '" ++ (toString (other - (1 : Int))) ++ "'"))
      let index := t'4
      axis := Rs.setIdx axis count index
      sign := Rs.setIdx sign count side
      count := count + (1 : Int)
    t'1 := count
  else
    let letters := (Gen.engine.Params.text (α := α) params "axis").getD ""
    let chars := Rs.chars letters
    if (Int.ofNat chars.size) ≠ (3 : Int) then
      throw ((Gen.engine.CreateError.illegal (α := α)) "Invalid value for axis")
    for (slot, letter) in chars.mapIdx fun k x => ((k : Int), x) do
      let mut t'10 : (Int × Bool) := default
      match letter with
      | 'e' =>
        t'10 := ((0 : Int), false)
      | 'w' =>
        t'10 := ((0 : Int), true)
      | 'n' =>
        t'10 := ((1 : Int), false)
      | 's' =>
        t'10 := ((1 : Int), true)
      | 'u' =>
        t'10 := ((2 : Int), false)
      | 'd' =>
        t'10 := ((2 : Int), true)
      | _ =>
        throw ((Gen.engine.CreateError.illegal (α := α)) "Invalid value for axis")
      let (index, flipped) := t'10
      axis := Rs.setIdx axis slot index
      sign := Rs.setIdx sign slot (if flipped = true then (-1.0 : α) else (1.0 : α))
    t'1 := (3 : Int)
  let count := t'1
  for left in Rs.rangeI (0 : Int) (4 : Int) do
    for right in Rs.rangeI (0 : Int) (4 : Int) do
      if (left ≠ right) ∧ ((Rs.idx axis left) = (Rs.idx axis right)) then
        throw ((Gen.engine.CreateError.illegal (α := α)) "axisswap: duplicate axes specified")
  let legal := match count with | 4 => true | 3 => (Rs.slice axis (0 : Int) (3 : Int)).all (fun (index : Int) => decide (index < (3 : Int))) | 2 => (decide ((Rs.idx axis (0 : Int)) < (2 : Int))) && (decide ((Rs.idx axis (1 : Int)) < (2 : Int))) | _ => false
  if ¬ (legal = true) then
    throw (bad_order ())
  let plain_swap := ((((decide (count = (2 : Int))) && (decide ((Rs.idx axis (0 : Int)) = (1 : Int)))) && (decide ((Rs.idx axis (1 : Int)) = (0 : Int)))) && (decide (Num.eq (Rs.idx sign (0 : Int)) (1.0 : α)))) && (decide (Num.eq (Rs.idx sign (1 : Int)) (1.0 : α)))
  return some (Gen.projections.axisswap.AxisSwap.toStep (α := α) ({ axis := axis, sign := sign, count := count, plain_swap := plain_swap } : (Gen.projections.axisswap.AxisSwap α)))

end ProjModel
