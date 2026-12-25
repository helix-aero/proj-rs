-- Written by formal/extract from src/iso19111/model.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.iso19111.crs_ops.s00
import ProjModel.Gen.iso19111.crs_ops.s03
import ProjModel.Gen.iso19111.equiv.s00
import ProjModel.Gen.iso19111.equiv.s02
import ProjModel.Gen.iso19111.factory.s03
import ProjModel.Gen.iso19111.model.s00
import ProjModel.Gen.iso19111.model.s01
import ProjModel.Gen.iso19111.model.s03

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.iso19111.model.Crs.is_dynamic_with {α : Type} [Num α] (self : (Gen.iso19111.model.Crs α)) (wgs84 : Gen.iso19111.crs_ops.Wgs84Dynamic) : Bool := Id.run do
  if (wgs84 = Gen.iso19111.crs_ops.Wgs84Dynamic.TreatAsDynamic) ∧ (((Gen.iso19111.crs_ops.named_wgs84 (α := α)) self) = true) then
    return true
  return Gen.iso19111.model.Crs.is_dynamic (α := α) self

@[nospecialize] def Gen.iso19111.model.VerticalCRS.datum_non_null {α : Type} [Num α] (self : (Gen.iso19111.model.VerticalCRS α)) (db : (Gen.iso19111.factory.DatabaseContext α)) : (Option (Gen.iso19111.model.VerticalReferenceFrame α)) := do
  match Gen.iso19111.model.VerticalCRS.datum' (α := α) self with
  | some datum =>
    return (← some datum)
  | _ =>
    pure ()
  let t'3 ← Gen.iso19111.model.VerticalCRS.datum_ensemble (α := α) self
  let ensemble := t'3
  let registered := (Rs.getO (Gen.iso19111.model.DatumEnsemble.identifiers (α := α) ensemble) 0).bind (fun (id' : Gen.iso19111.model.Identifier) => (Gen.iso19111.factory.AuthorityFactory.create_vertical_datum (α := α) ((Gen.iso19111.factory.AuthorityFactory.create (α := α)) db (Gen.iso19111.model.Identifier.code_space' (α := α) id')) (Gen.iso19111.model.Identifier.code' (α := α) id')).toOption)
  some (registered.getD ((Gen.iso19111.model.VerticalReferenceFrame.named (α := α)) (Gen.iso19111.model.DatumEnsemble.name (α := α) ensemble)))

@[nospecialize] def Gen.iso19111.model.VerticalCRS.same_datum {α : Type} [Num α] (self : (Gen.iso19111.model.VerticalCRS α)) (other : (Gen.iso19111.model.VerticalCRS α)) (db : (Gen.iso19111.factory.DatabaseContext α)) : Bool :=
  match (Gen.iso19111.model.VerticalCRS.datum_non_null (α := α) self db, Gen.iso19111.model.VerticalCRS.datum_non_null (α := α) other db) with | (some left, some right) => (Gen.iso19111.equiv.vertical_equivalent (α := α)) left right Gen.iso19111.equiv.Equivalence.Equivalent | _ => false

@[nospecialize] def Gen.iso19111.model.Transformation.with_proj_grid_names {α : Type} [Num α] (self : (Gen.iso19111.model.Transformation α)) (db : (Gen.iso19111.factory.DatabaseContext α)) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.Transformation α)) := do
  let mut self := self
  for t'2 in Rs.rangeI 0 (Int.ofNat self.parameters.size) do
    let t'5 := t'2
    match (Rs.idx self.parameters t'5).value with
    | Gen.iso19111.model.ParameterValue.Filename name =>
      let t'6 ← Gen.iso19111.factory.DatabaseContext.proj_grid_name (α := α) db name
      match t'6 with
      | some proj_name =>
        self := ({ self with parameters := Rs.setIdx self.parameters t'5 ({ (Rs.idx self.parameters t'5) with value := Gen.iso19111.model.ParameterValue.Filename proj_name } : (Gen.iso19111.model.Parameter α)) } : (Gen.iso19111.model.Transformation α))
      | _ =>
        pure ()
    | _ =>
      pure ()
  return self

end ProjModel
