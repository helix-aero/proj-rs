-- Written by formal/extract from src/iso19111/compound.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.iso19111.model.s00

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.iso19111.compound.ballpark_scale {α : Type} [Num α] (src : (Gen.iso19111.model.Axis α)) (dst : (Option (Gen.iso19111.model.Axis α))) : (Option α) := Id.run do
  let conv_src := Gen.iso19111.model.UnitOfMeasure.conversion_to_si (α := α) (Gen.iso19111.model.Axis.unit' (α := α) src)
  let conv_dst := (Option.map (fun (axis : (Gen.iso19111.model.Axis α)) => Gen.iso19111.model.UnitOfMeasure.conversion_to_si (α := α) (Gen.iso19111.model.Axis.unit' (α := α) axis)) dst).getD (1.0 : α)
  if Num.eq conv_dst (0.0 : α) then
    return none
  let dst_up := (Option.map (fun (axis : (Gen.iso19111.model.Axis α)) => decide ((Gen.iso19111.model.Axis.direction' (α := α) axis) = "up")) dst).getD true
  let dst_down := (Option.map (fun (axis : (Gen.iso19111.model.Axis α)) => decide ((Gen.iso19111.model.Axis.direction' (α := α) axis) = "down")) dst).getD false
  let src_up := decide ((Gen.iso19111.model.Axis.direction' (α := α) src) = "up")
  let src_down := decide ((Gen.iso19111.model.Axis.direction' (α := α) src) = "down")
  let reversal := (src_up && dst_down) || (src_down && dst_up)
  let factor := conv_src / conv_dst
  return some (if reversal = true then (-factor) else factor)

end ProjModel
