-- Written by formal/extract from src/iso19111/compound.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.iso19111.compound.s02
import ProjModel.Gen.iso19111.compound.s03
import ProjModel.Gen.iso19111.derived.s03
import ProjModel.Gen.iso19111.equiv.s00
import ProjModel.Gen.iso19111.factory.s03
import ProjModel.Gen.iso19111.model.s00
import ProjModel.Gen.iso19111.model.s01
import ProjModel.Gen.iso19111.model.s05
import ProjModel.Gen.iso19111.model.s10

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

def Gen.iso19111.compound.proj_based_horiz_vertical_horiz {α : Type} [Num α] (source : (Gen.iso19111.model.Crs α)) (target : (Gen.iso19111.model.Crs α)) (first : (Gen.iso19111.model.CoordinateOperation α)) (vertical : (Gen.iso19111.model.CoordinateOperation α)) (last : (Gen.iso19111.model.CoordinateOperation α)) (interpolation : (Gen.iso19111.model.Crs α)) : (Option (Gen.iso19111.model.CoordinateOperation α)) := do
  let mut steps : (Array (Gen.iso19111.model.CoordinateOperation α)) := #[]
  if ¬ (((Gen.iso19111.compound.is_null_offset (α := α)) first) = true) then
    steps := steps.push first
  steps := steps.push vertical
  if ¬ (((Gen.iso19111.compound.is_null_offset (α := α)) last) = true) then
    steps := steps.push last
  let cancels := (decide ((Int.ofNat steps.size) = (3 : Int))) && (Gen.iso19111.model.CoordinateOperation.is_equivalent_to_with (α := α) (Gen.iso19111.model.CoordinateOperation.inverse (α := α) last) first Gen.iso19111.equiv.Equivalence.Equivalent)
  let name := if cancels = true then (let helper := if (Rs.startsWith (Gen.iso19111.model.CoordinateOperation.name (α := α) first) (Rs.pStr "Inverse of")) = true then (Gen.iso19111.model.CoordinateOperation.name (α := α) last) else (Gen.iso19111.model.CoordinateOperation.name (α := α) first); (Gen.iso19111.model.CoordinateOperation.name (α := α) vertical) ++ " using " ++ helper) else (Rs.join (steps.map (Gen.iso19111.model.CoordinateOperation.name (α := α))) " + ")
  let accuracy := (Gen.iso19111.compound.accuracy_sum (α := α)) steps
  let remarks := if cancels = true then ((Gen.iso19111.compound.get_remarks (α := α)) #[first, vertical]) else ((Gen.iso19111.compound.get_remarks (α := α)) steps)
  let domain := ((Gen.iso19111.derived.joint_extent (α := α)) steps).join
  let t'1 ← (Gen.iso19111.compound.proj_based_operation (α := α)) name source target steps accuracy ({ kind := Gen.iso19111.model.ProjBasedKind.HorizVerticalHoriz, horizontal := first, vertical := vertical, last := some last, interpolation := interpolation, inverted := false } : (Gen.iso19111.model.ProjBased α))
  let mut operation := t'1
  match operation with
  | Gen.iso19111.model.CoordinateOperation.Concatenated concatenated =>
    let mut concatenated := concatenated
    concatenated := ({ concatenated with computed_name := !cancels } : (Gen.iso19111.model.ConcatenatedOperation α))
    operation := Gen.iso19111.model.CoordinateOperation.Concatenated concatenated
    concatenated := ({ concatenated with identified := ({ concatenated.identified with domains := domain.toArray } : (Gen.iso19111.model.Identified α)) } : (Gen.iso19111.model.ConcatenatedOperation α))
    operation := Gen.iso19111.model.CoordinateOperation.Concatenated concatenated
    concatenated := ({ concatenated with identified := ({ concatenated.identified with remarks := remarks } : (Gen.iso19111.model.Identified α)) } : (Gen.iso19111.model.ConcatenatedOperation α))
    operation := Gen.iso19111.model.CoordinateOperation.Concatenated concatenated
  | _ =>
    pure ()
  some operation

def Gen.iso19111.compound.horiz_vertical_horiz_checked {α : Type} [Num α] (source : (Gen.iso19111.model.Crs α)) (target : (Gen.iso19111.model.Crs α)) (first : (Gen.iso19111.model.CoordinateOperation α)) (vertical : (Gen.iso19111.model.CoordinateOperation α)) (last : (Gen.iso19111.model.CoordinateOperation α)) (interpolation : (Gen.iso19111.model.Crs α)) (context : (Gen.iso19111.factory.CoordinateOperationContext α)) : (Option (Gen.iso19111.model.CoordinateOperation α)) := Id.run do
  let mut steps : (Array (Gen.iso19111.model.CoordinateOperation α)) := #[]
  if ¬ (((Gen.iso19111.compound.is_null_offset (α := α)) first) = true) then
    steps := steps.push first
  steps := steps.push vertical
  if ¬ (((Gen.iso19111.compound.is_null_offset (α := α)) last) = true) then
    steps := steps.push last
  if ((Gen.iso19111.factory.CoordinateOperationContext.disallows_empty_intersection (α := α) context) = true) ∧ (((Gen.iso19111.derived.joint_extent (α := α)) steps).isNone = true) then
    return none
  return (Gen.iso19111.compound.proj_based_horiz_vertical_horiz (α := α)) source target first vertical last interpolation

end ProjModel
