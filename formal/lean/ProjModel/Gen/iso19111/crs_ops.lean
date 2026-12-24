-- Written by formal/extract from src/iso19111/crs_ops.rs. Do not edit.
import ProjModel.Base
import ProjModel.Gen.iso19111.buildop

set_option linter.unusedVariables false
set_option maxRecDepth 100000

namespace ProjModel

namespace Gen.iso19111.crs_ops

inductive ParameterLinearUnit (α : Type) where
  | Relabel (f0 : (Gen.iso19111.model.UnitOfMeasure α))
  | Convert (f0 : (Gen.iso19111.model.UnitOfMeasure α))
deriving Inhabited

inductive Wgs84Dynamic where
  | Static
  | TreatAsDynamic
deriving Inhabited, Repr, DecidableEq
def Wgs84Dynamic.toIdx : Wgs84Dynamic → Int
  | .Static => 0
  | .TreatAsDynamic => 1

def replace_linear_axis {α : Type} [Num α] (axis : (Gen.iso19111.model.Axis α)) (unit : (Gen.iso19111.model.UnitOfMeasure α)) : (Gen.iso19111.model.Axis α) := Id.run do
  let mut axis := axis
  if axis.unit.kind = Gen.iso19111.model.UnitKind.Linear then
    axis := ({ axis with unit := unit } : (Gen.iso19111.model.Axis α))
  return axis

def same_measure_unit {α : Type} [Num α] (left : (Gen.iso19111.model.UnitOfMeasure α)) (right : (Gen.iso19111.model.UnitOfMeasure α)) : Bool :=
  (decide ((Gen.iso19111.model.UnitOfMeasure.name' (α := α) left) = (Gen.iso19111.model.UnitOfMeasure.name' (α := α) right))) && (decide ((Num.abs ((Gen.iso19111.model.UnitOfMeasure.conversion_to_si (α := α) left) - (Gen.iso19111.model.UnitOfMeasure.conversion_to_si (α := α) right))) ≤ (1.0e-12 : α)))

end Gen.iso19111.crs_ops

end ProjModel
