-- Written by formal/extract from src/iso19111/projfam.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.iso19111.model.s00
import ProjModel.Gen.iso19111.projfam.s00
import ProjModel.Gen.iso19111.projstring.s00

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.iso19111.projfam.check_peirce_q_export {α : Type} [Num α] (latitude : α) (scale : α) : (Except Gen.iso19111.model.FactoryError Unit) := do
  if (Num.abs ((Num.abs latitude) - (Rs.fracPi2 : α))) > (1.0e-10 : α) then
    throw (Gen.iso19111.model.FactoryError.Format "peirce_q needs a latitude of projection centre of +-90")
  if (Num.abs (scale - (1.0 : α))) > (1.0e-10 : α) then
    throw (Gen.iso19111.model.FactoryError.Format "peirce_q needs a scale factor of 1")
  return ()

@[nospecialize] def Gen.iso19111.projfam.polar_axes {α : Type} [Num α] (proj : String) (tokens : (Array (String × String))) : (Option Gen.iso19111.projfam.Pole) := do
  if ¬ ((match proj with | "stere" | "laea" => true | _ => false) = true) then
    return (← none)
  let t'1 ← (Rs.parseF ((Gen.iso19111.projstring.token (α := α)) tokens "lat_0") : Except Unit α).toOption
  let lat_0 := t'1
  if (Num.abs ((Num.abs lat_0) - (90.0 : α))) ≥ (1.0e-10 : α) then
    return (← none)
  some (if lat_0 > (0.0 : α) then Gen.iso19111.projfam.Pole.North else Gen.iso19111.projfam.Pole.South)

end ProjModel
