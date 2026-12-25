-- Written by formal/extract from src/iso19111/niche.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.iso19111.model.s01
import ProjModel.Gen.iso19111.model.s03
import ProjModel.Gen.iso19111.niche.s02

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.iso19111.niche.ParametricCRS.is_equivalent_to {α : Type} [Num α] (self : (Gen.iso19111.niche.ParametricCRS α)) (other : (Gen.iso19111.niche.ParametricCRS α)) : Bool :=
  ((decide ((Gen.iso19111.niche.ParametricCRS.name (α := α) self) = (Gen.iso19111.niche.ParametricCRS.name (α := α) other))) && (decide ((Gen.iso19111.niche.ParametricDatum.name (α := α) self.datum) = (Gen.iso19111.niche.ParametricDatum.name (α := α) other.datum)))) && (Gen.iso19111.model.CoordinateSystem.is_equivalent_to (α := α) (Gen.iso19111.model.CoordinateSystem.Parametric self.coordinate_system) (Gen.iso19111.model.CoordinateSystem.Parametric other.coordinate_system))

@[nospecialize] def Gen.iso19111.niche.TemporalCRS.is_equivalent_to {α : Type} [Num α] (self : (Gen.iso19111.niche.TemporalCRS α)) (other : (Gen.iso19111.niche.TemporalCRS α)) : Bool :=
  ((decide ((Gen.iso19111.niche.TemporalCRS.name (α := α) self) = (Gen.iso19111.niche.TemporalCRS.name (α := α) other))) && (Gen.iso19111.niche.TemporalDatum.is_equivalent_to (α := α) self.datum other.datum)) && (Gen.iso19111.model.CoordinateSystem.is_equivalent_to (α := α) (Gen.iso19111.model.CoordinateSystem.Temporal self.coordinate_system) (Gen.iso19111.model.CoordinateSystem.Temporal other.coordinate_system))

end ProjModel
