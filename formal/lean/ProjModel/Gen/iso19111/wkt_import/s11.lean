-- Written by formal/extract from src/iso19111/wkt_import.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.iso19111.equiv.s00
import ProjModel.Gen.iso19111.model.s00
import ProjModel.Gen.iso19111.model.s01
import ProjModel.Gen.iso19111.model.s03
import ProjModel.Gen.iso19111.model.s05
import ProjModel.Gen.iso19111.model.s10
import ProjModel.Gen.iso19111.wkt_import.s02

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

partial def Gen.iso19111.wkt_import.are_more_or_less_equivalent {α : Type} [Num α] (left : (Gen.iso19111.model.Crs α)) (right : (Gen.iso19111.model.Crs α)) : Bool := Id.run do
  let (left_ids, right_ids) := (Gen.iso19111.model.Crs.identifiers (α := α) left, Gen.iso19111.model.Crs.identifiers (α := α) right)
  let t'1 := (left_ids, right_ids)
  let (part__2, part__3) := t'1
  if ((part__2.size = 1)) ∧ ((part__3.size = 1)) then
    let l := Rs.idx part__2 0
    let r := Rs.idx part__3 0
    if ((Gen.iso19111.model.Identifier.code' (α := α) l) = (Gen.iso19111.model.Identifier.code' (α := α) r)) ∧ ((Gen.iso19111.model.Identifier.code_space' (α := α) l) = (Gen.iso19111.model.Identifier.code_space' (α := α) r)) then
      return true
  else
    match t'1 with
    | _ =>
      pure ()
  let equivalent := match (left, right) with | (Gen.iso19111.model.Crs.Geographic left'4, Gen.iso19111.model.Crs.Geographic right'5) => Gen.iso19111.model.GeographicCRS.is_equivalent_to_with (α := α) left'4 right'5 Gen.iso19111.equiv.Equivalence.Equivalent | _ => Gen.iso19111.model.Crs.is_equivalent_to_with (α := α) left right Gen.iso19111.equiv.Equivalence.Equivalent
  if equivalent = true then
    return true
  let t'6 := (left, right)
  match t'6 with
  | (Gen.iso19111.model.Crs.Compound compound, other) =>
    if (¬ ((match other with | Gen.iso19111.model.Crs.Compound _ => true | _ => false) = true)) then
      return (Option.map (fun (vertical : (Gen.iso19111.model.Crs α)) => (Gen.iso19111.wkt_import.are_more_or_less_equivalent (α := α)) vertical other) (Rs.getO (Gen.iso19111.model.CompoundCRS.components' (α := α) compound) (1 : Int))).getD false
    else
      match t'6 with
      | (other, Gen.iso19111.model.Crs.Compound compound) =>
        if (¬ ((match other with | Gen.iso19111.model.Crs.Compound _ => true | _ => false) = true)) then
          return (Option.map (fun (vertical : (Gen.iso19111.model.Crs α)) => (Gen.iso19111.wkt_import.are_more_or_less_equivalent (α := α)) other vertical) (Rs.getO (Gen.iso19111.model.CompoundCRS.components' (α := α) compound) (1 : Int))).getD false
        else
          match t'6 with
          | _ =>
            return false
      | _ =>
        match t'6 with
        | _ =>
          return false
  | _ =>
    match t'6 with
    | (other, Gen.iso19111.model.Crs.Compound compound) =>
      if (¬ ((match other with | Gen.iso19111.model.Crs.Compound _ => true | _ => false) = true)) then
        return (Option.map (fun (vertical : (Gen.iso19111.model.Crs α)) => (Gen.iso19111.wkt_import.are_more_or_less_equivalent (α := α)) other vertical) (Rs.getO (Gen.iso19111.model.CompoundCRS.components' (α := α) compound) (1 : Int))).getD false
      else
        match t'6 with
        | _ =>
          return false
    | _ =>
      match t'6 with
      | _ =>
        return false

def Gen.iso19111.wkt_import.check_steps_chaining {α : Type} [Num α] (steps : (Array (Gen.iso19111.model.ConcatenatedStep α))) (source : (Gen.iso19111.model.Crs α)) (target : (Gen.iso19111.model.Crs α)) : (Except Gen.iso19111.model.FactoryError Unit) := do
  let inconsistent := fun (_ : Unit) => Gen.iso19111.model.FactoryError.Invalid "Inconsistent chaining of CRS in operations"
  for index in Rs.rangeI (1 : Int) (Int.ofNat steps.size) do
    match (((Gen.iso19111.wkt_import.effective (α := α)) (Rs.idx steps index)).1, ((Gen.iso19111.wkt_import.effective (α := α)) (Rs.idx steps (index - (1 : Int)))).2) with
    | (some current, some previous) =>
      if ¬ (((Gen.iso19111.wkt_import.are_more_or_less_equivalent (α := α)) current previous) = true) then
        throw (inconsistent ())
    | _ =>
      pure ()
  match (Rs.getO steps 0).bind (fun (step : (Gen.iso19111.model.ConcatenatedStep α)) => ((Gen.iso19111.wkt_import.effective (α := α)) step).1) with
  | some first =>
    if ¬ (((Gen.iso19111.wkt_import.are_more_or_less_equivalent (α := α)) first source) = true) then
      throw (inconsistent ())
  | _ =>
    pure ()
  match (steps.back?).bind (fun (step : (Gen.iso19111.model.ConcatenatedStep α)) => ((Gen.iso19111.wkt_import.effective (α := α)) step).2) with
  | some last =>
    if ¬ (((Gen.iso19111.wkt_import.are_more_or_less_equivalent (α := α)) last target) = true) then
      throw (inconsistent ())
  | _ =>
    pure ()
  return ()

def Gen.iso19111.wkt_import.fix_transformation_direction {α : Type} [Num α] (source : (Gen.iso19111.model.Crs α)) (steps : (Array (Gen.iso19111.model.ConcatenatedStep α))) (index : Int) : (Array (Gen.iso19111.model.ConcatenatedStep α)) := Id.run do
  let mut steps := steps
  let (some step_source, some step_target) := (Gen.iso19111.model.CoordinateOperation.source_crs (α := α) (Rs.idx steps index).operation, Gen.iso19111.model.CoordinateOperation.target_crs (α := α) (Rs.idx steps index).operation)
    | return steps
  let previous := if index = (0 : Int) then (some source) else (Gen.iso19111.model.CoordinateOperation.target_crs (α := α) (Rs.idx steps (index - (1 : Int))).operation)
  let some previous'1 := previous
    | return steps
  if ((Gen.iso19111.wkt_import.are_more_or_less_equivalent (α := α)) step_source previous'1) = true then
    return steps
  if ((Gen.iso19111.wkt_import.are_more_or_less_equivalent (α := α)) step_target previous'1) = true then
    steps := Rs.setIdx steps index ({ (Rs.idx steps index) with operation := Gen.iso19111.model.CoordinateOperation.inverse (α := α) (Rs.idx steps index).operation } : (Gen.iso19111.model.ConcatenatedStep α))
  return steps

end ProjModel
