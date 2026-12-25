-- Written by formal/extract from src/iso19111/convmethod.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.iso19111.model.s00

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.iso19111.convmethod.degree {α : Type} [Num α] : (Gen.iso19111.model.UnitOfMeasure α) :=
  Gen.iso19111.model.UnitOfMeasure.degree (α := α)

@[nospecialize] def Gen.iso19111.convmethod.angle_value {α : Type} [Num α] (value : α) : (Gen.iso19111.model.ParameterValue α) :=
  Gen.iso19111.model.ParameterValue.Measure ({ value := value, unit := Gen.iso19111.convmethod.degree (α := α) } : (Gen.iso19111.model.Measure α))

@[nospecialize] def Gen.iso19111.convmethod.metre {α : Type} [Num α] : (Gen.iso19111.model.UnitOfMeasure α) :=
  Gen.iso19111.model.UnitOfMeasure.metre (α := α)

@[nospecialize] def Gen.iso19111.convmethod.length_value {α : Type} [Num α] (value : α) : (Gen.iso19111.model.ParameterValue α) :=
  Gen.iso19111.model.ParameterValue.Measure ({ value := value, unit := Gen.iso19111.convmethod.metre (α := α) } : (Gen.iso19111.model.Measure α))

@[nospecialize] def Gen.iso19111.convmethod.passthrough {α : Type} [Num α] (measure : (Gen.iso19111.model.Measure α)) : (Gen.iso19111.model.ParameterValue α) :=
  Gen.iso19111.model.ParameterValue.Measure measure

end ProjModel
