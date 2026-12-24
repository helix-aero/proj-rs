-- Written by formal/extract from src/iso19111/projfam.rs. Do not edit.
import ProjModel.Base
import ProjModel.Gen.iso19111.buildop
import ProjModel.Gen.iso19111.parammap

set_option linter.unusedVariables false
set_option maxRecDepth 100000

namespace ProjModel

namespace Gen.iso19111.projfam

inductive Pole where
  | North
  | South
deriving Inhabited, Repr, DecidableEq
def Pole.toIdx : Pole → Int
  | .North => 0
  | .South => 1

def check_peirce_q_export {α : Type} [Num α] (latitude : α) (scale : α) : (Except Gen.iso19111.model.FactoryError Unit) := do
  if (Num.abs ((Num.abs latitude) - (Rs.fracPi2 : α))) > (1.0e-10 : α) then
    throw (Gen.iso19111.model.FactoryError.Format "peirce_q needs a latitude of projection centre of +-90")
  if (Num.abs (scale - (1.0 : α))) > (1.0e-10 : α) then
    throw (Gen.iso19111.model.FactoryError.Format "peirce_q needs a scale factor of 1")
  return ()

def default_value {α : Type} [Num α] (proj : String) (param : Gen.iso19111.parammap.ParamMap) : (Option α) :=
  if ((decide (proj = "peirce_q")) && (decide (param.proj_name = (some "lat_0")))) then some (90.0 : α) else none

def spherical_method_code {α : Type} [Num α] (proj : String) (inverse_flattening : α) : (Option Int) :=
  (let sphere := decide (Num.eq inverse_flattening (0.0 : α)); match (proj, sphere) with | ("laea", true) => some (1027 : Int) | ("eqc", true) => some (1029 : Int) | _ => none)

end Gen.iso19111.projfam

end ProjModel
