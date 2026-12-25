-- Written by formal/extract from src/iso19111/buildop/transformations.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.iso19111.buildop.transformations.s00
import ProjModel.Gen.iso19111.model.s00

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.iso19111.buildop.transformations.arc_second {α : Type} [Num α] (value : α) : (Gen.iso19111.model.ParameterValue α) :=
  Gen.iso19111.model.ParameterValue.Measure ({ value := value, unit := (Gen.iso19111.model.UnitOfMeasure.new (α := α)) "arc-second" ((Num.pi : α) / (648000.0 : α)) Gen.iso19111.model.UnitKind.Angular } : (Gen.iso19111.model.Measure α))

@[nospecialize] def Gen.iso19111.buildop.transformations.empty_domain {α : Type} [Num α] : (Gen.iso19111.model.ObjectDomain α) :=
  ({ scope := none, area := none, south := none, west := none, north := none, east := none, vertical := none, temporal := none } : (Gen.iso19111.model.ObjectDomain α))

@[nospecialize] def Gen.iso19111.buildop.transformations.parts_per_million {α : Type} [Num α] (value : α) : (Gen.iso19111.model.ParameterValue α) :=
  Gen.iso19111.model.ParameterValue.Measure ({ value := value, unit := (Gen.iso19111.model.UnitOfMeasure.new (α := α)) "parts per million" (1.0e-6 : α) Gen.iso19111.model.UnitKind.Scale } : (Gen.iso19111.model.Measure α))

@[nospecialize] def Gen.iso19111.buildop.transformations.helmert_values {α : Type} [Num α] (translation : (Array α)) (rotation : (Array α)) (scale : α) : (Array (Gen.iso19111.model.ParameterValue α)) := Id.run do
  let mut values := translation.map (fun (value : α) => (Gen.iso19111.model.ParameterValue.length (α := α)) value)
  values := values ++ (rotation.map (fun (value : α) => (Gen.iso19111.buildop.transformations.arc_second (α := α)) value))
  values := values.push ((Gen.iso19111.buildop.transformations.parts_per_million (α := α)) scale)
  return values

@[nospecialize] def Gen.iso19111.buildop.transformations.rate_values {α : Type} [Num α] (rates : (Array α)) : (Array (Gen.iso19111.model.ParameterValue α)) := Id.run do
  let mut values : (Array (Gen.iso19111.model.ParameterValue α)) := #[]
  for (index, value) in rates.mapIdx fun k x => ((k : Int), x) do
    values := values.push (let t'1 := index; (let part__2 := t'1; if ((0 : Int) ≤ part__2 ∧ part__2 ≤ (2 : Int)) then (Gen.iso19111.model.ParameterValue.Measure ({ value := value, unit := (Gen.iso19111.model.UnitOfMeasure.new (α := α)) "metre per year" ((1.0 : α) / (Gen.iso19111.buildop.transformations.YEAR (α := α) : α)) Gen.iso19111.model.UnitKind.Linear } : (Gen.iso19111.model.Measure α))) else (let part__3 := t'1; if ((3 : Int) ≤ part__3 ∧ part__3 ≤ (5 : Int)) then (Gen.iso19111.model.ParameterValue.Measure ({ value := value, unit := (Gen.iso19111.model.UnitOfMeasure.new (α := α)) "arc-second per year" (((Num.pi : α) / (648000.0 : α)) / (Gen.iso19111.buildop.transformations.YEAR (α := α) : α)) Gen.iso19111.model.UnitKind.Angular } : (Gen.iso19111.model.Measure α))) else (match t'1 with | _ => Gen.iso19111.model.ParameterValue.Measure ({ value := value, unit := (Gen.iso19111.model.UnitOfMeasure.new (α := α)) "parts per million per year" ((1.0e-6 : α) / (Gen.iso19111.buildop.transformations.YEAR (α := α) : α)) Gen.iso19111.model.UnitKind.Scale } : (Gen.iso19111.model.Measure α))))))
  return values

@[nospecialize] def Gen.iso19111.buildop.transformations.time_dependent_values {α : Type} [Num α] (helmert : (Array α)) (rates : (Array α)) (epoch : α) : (Array (Gen.iso19111.model.ParameterValue α)) := Id.run do
  let mut values := (Gen.iso19111.buildop.transformations.helmert_values (α := α)) #[Rs.idx helmert (0 : Int), Rs.idx helmert (1 : Int), Rs.idx helmert (2 : Int)] #[Rs.idx helmert (3 : Int), Rs.idx helmert (4 : Int), Rs.idx helmert (5 : Int)] (Rs.idx helmert (6 : Int))
  values := values ++ ((Gen.iso19111.buildop.transformations.rate_values (α := α)) rates)
  values := values.push (Gen.iso19111.model.ParameterValue.Measure ({ value := epoch, unit := (Gen.iso19111.model.UnitOfMeasure.new (α := α)) "year" (Gen.iso19111.buildop.transformations.YEAR (α := α) : α) Gen.iso19111.model.UnitKind.Time } : (Gen.iso19111.model.Measure α)))
  return values

end ProjModel
