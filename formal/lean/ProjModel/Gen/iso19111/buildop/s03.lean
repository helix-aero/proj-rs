-- Written by formal/extract from src/iso19111/buildop.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.iso19111.buildop.s01
import ProjModel.Gen.iso19111.equiv.s00
import ProjModel.Gen.iso19111.model.s00
import ProjModel.Gen.iso19111.model.s01
import ProjModel.Gen.iso19111.model.s02

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.iso19111.buildop.parameter_equivalent {α : Type} [Num α] (left : (Gen.iso19111.model.Parameter α)) (right : (Gen.iso19111.model.Parameter α)) (criterion : Gen.iso19111.equiv.Equivalence) : Bool :=
  ((Gen.iso19111.buildop.parameter_names_match (α := α)) left right criterion) && (Gen.iso19111.model.ParameterValue.is_equivalent_to_with (α := α) left.value right.value criterion)

@[nospecialize] def Gen.iso19111.buildop.one_way_parameters {α : Type} [Num α] (left : (Array (Gen.iso19111.model.Parameter α))) (right : (Array (Gen.iso19111.model.Parameter α))) (criterion : Gen.iso19111.equiv.Equivalence) : Bool := Id.run do
  let mut used := Array.replicate (Int.toNat (Int.ofNat right.size)) false
  for parameter in left do
    let mut equivalent := false
    let mut same_name_different_value := false
    for (index, other) in right.mapIdx fun k x => ((k : Int), x) do
      if (Rs.idx used index) = true then
        continue
      if ((Gen.iso19111.buildop.parameter_equivalent (α := α)) parameter other criterion) = true then
        used := Rs.setIdx used index true
        equivalent := true
        break
      else
        if ((Gen.iso19111.buildop.parameter_names_match (α := α)) parameter other criterion) = true then
          same_name_different_value := true
          used := Rs.setIdx used index true
          break
    if equivalent = true then
      continue
    if (same_name_different_value = true) ∨ (¬ (((Gen.iso19111.buildop.neutral_parameter (α := α)) parameter) = true)) then
      return false
  return true

@[nospecialize] def Gen.iso19111.buildop.values_equivalent {α : Type} [Num α] (left : (Array (Gen.iso19111.model.Parameter α))) (right : (Array (Gen.iso19111.model.Parameter α))) (criterion : Gen.iso19111.equiv.Equivalence) : Bool := Id.run do
  if criterion = Gen.iso19111.equiv.Equivalence.Strict then
    return (decide ((Int.ofNat left.size) = (Int.ofNat right.size))) && ((left.zip right).all (fun ((left'1, right'2) : ((Gen.iso19111.model.Parameter α) × (Gen.iso19111.model.Parameter α))) => (Gen.iso19111.buildop.parameter_equivalent (α := α)) left'1 right'2 criterion))
  return ((Gen.iso19111.buildop.one_way_parameters (α := α)) left right criterion) && ((Gen.iso19111.buildop.one_way_parameters (α := α)) right left criterion)

@[nospecialize] def Gen.iso19111.buildop.each_parameter_is_in {α : Type} [Num α] (left : (Array (Gen.iso19111.model.OperationParameter α))) (right : (Array (Gen.iso19111.model.OperationParameter α))) (criterion : Gen.iso19111.equiv.Equivalence) : Bool := Id.run do
  let mut used := Array.replicate (Int.toNat (Int.ofNat right.size)) false
  for parameter in left do
    let some index := ((right.mapIdx fun k x => ((k : Int), x)).findIdx? (fun ((index, other) : (Int × (Gen.iso19111.model.OperationParameter α))) => (!(Rs.idx used index)) && (Gen.iso19111.model.OperationParameter.is_equivalent_to_with (α := α) parameter other criterion))).map Int.ofNat
      | return false
    used := Rs.setIdx used index true
  return true

end ProjModel
