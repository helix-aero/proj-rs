-- Written by formal/extract from src/iso19111/model.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.iso19111.bound_export.s05
import ProjModel.Gen.iso19111.convmethod.s00
import ProjModel.Gen.iso19111.convmethod.s03
import ProjModel.Gen.iso19111.convmethod.s04
import ProjModel.Gen.iso19111.equiv.s00
import ProjModel.Gen.iso19111.equiv.s05
import ProjModel.Gen.iso19111.factory.s03
import ProjModel.Gen.iso19111.model.s00
import ProjModel.Gen.iso19111.model.s01
import ProjModel.Gen.iso19111.wkt.s00
import ProjModel.Gen.iso19111.wkt.s04
import ProjModel.Gen.iso19111.wkt.s05

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.iso19111.model.Conversion.is_equivalent_to_with_source {α : Type} [Num α] (self : (Gen.iso19111.model.Conversion α)) (other : (Gen.iso19111.model.Conversion α)) (source : (Gen.iso19111.model.GeodeticCRS α)) (criterion : Gen.iso19111.equiv.Equivalence) : Bool := Id.run do
  if (Gen.iso19111.model.Conversion.is_equivalent_to_with (α := α) self other criterion) = true then
    return true
  if criterion = Gen.iso19111.equiv.Equivalence.Strict then
    return false
  let (some own_code, some other_code) := ((Gen.iso19111.convmethod.method_code (α := α)) self, (Gen.iso19111.convmethod.method_code (α := α)) other)
    | return false
  let one_sp := fun conversion => (Gen.iso19111.convmethod.convert_to_other_method (α := α)) source conversion (Gen.iso19111.convmethod.LCC_1SP (α := α) : Int)
  let same := fun (converted : (Option (Gen.iso19111.model.Conversion α))) (unchanged : (Gen.iso19111.model.Conversion α)) => (Option.map (fun (converted'1 : (Gen.iso19111.model.Conversion α)) => Gen.iso19111.model.Conversion.is_equivalent_to_with (α := α) converted'1 unchanged criterion) converted).getD false
  let t'2 := (own_code, other_code)
  let (part__3, part__4) := t'2
  if (part__3 = (Gen.iso19111.convmethod.LCC_2SP (α := α) : Int)) ∧ (part__4 = (Gen.iso19111.convmethod.LCC_2SP (α := α) : Int)) then
    return (Option.map (fun (unchanged : (Gen.iso19111.model.Conversion α)) => same (one_sp self) unchanged) (one_sp other)).getD false
  else
    let (part__5, part__6) := t'2
    if (part__5 = (Gen.iso19111.convmethod.LCC_1SP (α := α) : Int)) ∧ (part__6 = (Gen.iso19111.convmethod.LCC_2SP (α := α) : Int)) then
      return same (one_sp other) self
    else
      let (part__7, part__8) := t'2
      if (part__7 = (Gen.iso19111.convmethod.LCC_2SP (α := α) : Int)) ∧ (part__8 = (Gen.iso19111.convmethod.LCC_1SP (α := α) : Int)) then
        return same (one_sp self) other
      else
        let part__9 := t'2
        if (((part__9.1 = (Gen.iso19111.convmethod.MERCATOR_A (α := α) : Int)) ∧ (part__9.2 = (Gen.iso19111.convmethod.MERCATOR_B (α := α) : Int))) ∨ ((part__9.1 = (Gen.iso19111.convmethod.MERCATOR_B (α := α) : Int)) ∧ (part__9.2 = (Gen.iso19111.convmethod.MERCATOR_A (α := α) : Int)))) then
          return (same ((Gen.iso19111.convmethod.convert_to_other_method (α := α)) source self other_code) other) || (same ((Gen.iso19111.convmethod.convert_to_other_method (α := α)) source other own_code) self)
        else
          match t'2 with
          | _ =>
            return false

@[nospecialize] def Gen.iso19111.model.Crs.export_to_proj_string_with_database {α : Type} [Num α] (self : (Gen.iso19111.model.Crs α)) (db : (Gen.iso19111.factory.DatabaseContext α)) : (Except Gen.iso19111.model.FactoryError String) :=
  match self with | Gen.iso19111.model.Crs.Bound crs => (Gen.iso19111.bound_export.export_bound (α := α)) crs none (some db) | Gen.iso19111.model.Crs.Compound crs => (Gen.iso19111.bound_export.export_compound (α := α)) crs (some db) | other => Gen.iso19111.model.Crs.export_to_proj_string (α := α) other

@[nospecialize] def Gen.iso19111.model.Conversion.export_to_wkt {α : Type} [Num α] (self : (Gen.iso19111.model.Conversion α)) (formatter : (Gen.iso19111.wkt.WktFormatter α)) : (Except Gen.iso19111.model.FactoryError (String × (Gen.iso19111.wkt.WktFormatter α))) := do
  let mut formatter := formatter
  let t'2 ← Gen.iso19111.wkt.export_conversion (α := α) self formatter Gen.iso19111.wkt.BaseShape.NotSphere none
  formatter := t'2
  let t'3 := formatter.result
  formatter := ({ formatter with result := default } : (Gen.iso19111.wkt.WktFormatter α))
  return (t'3, formatter)

end ProjModel
