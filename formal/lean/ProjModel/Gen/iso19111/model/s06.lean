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

@[nospecialize] def Gen.iso19111.model.Conversion.is_equivalent_to_with_source.once {α : Type} [Num α] (rec' : ∀ (self : (Gen.iso19111.model.Conversion α)) (other : (Gen.iso19111.model.Conversion α)) (source : (Gen.iso19111.model.GeodeticCRS α)) (criterion : Gen.iso19111.equiv.Equivalence), Bool) (self : (Gen.iso19111.model.Conversion α)) (other : (Gen.iso19111.model.Conversion α)) (source : (Gen.iso19111.model.GeodeticCRS α)) (criterion : Gen.iso19111.equiv.Equivalence) : Bool := Id.run do
  if (Gen.iso19111.model.Conversion.is_equivalent_to_with (α := α) self other criterion) = true then
    return true
  if criterion = Gen.iso19111.equiv.Equivalence.Strict then
    return false
  let (some own_code, some other_code) := ((Gen.iso19111.convmethod.method_code (α := α)) self, (Gen.iso19111.convmethod.method_code (α := α)) other)
    | return false
  let t'1 := (own_code, other_code)
  let (part__2, part__3) := t'1
  if (part__2 = (Gen.iso19111.convmethod.LCC_2SP (α := α) : Int)) ∧ (part__3 = (Gen.iso19111.convmethod.LCC_2SP (α := α) : Int)) then
    return (Option.map (fun (left : (Gen.iso19111.model.Conversion α)) => (Option.map (fun (right : (Gen.iso19111.model.Conversion α)) => Gen.iso19111.model.Conversion.is_equivalent_to_with (α := α) left right criterion) ((Gen.iso19111.convmethod.convert_to_other_method (α := α)) source other (Gen.iso19111.convmethod.LCC_1SP (α := α) : Int))).getD false) ((Gen.iso19111.convmethod.convert_to_other_method (α := α)) source self (Gen.iso19111.convmethod.LCC_1SP (α := α) : Int))).getD false
  else
    let (part__4, part__5) := t'1
    if (part__4 = (Gen.iso19111.convmethod.LCC_1SP (α := α) : Int)) ∧ (part__5 = (Gen.iso19111.convmethod.LCC_2SP (α := α) : Int)) then
      return rec' other self source criterion
    else
      let part__6 := t'1
      if (((part__6.1 = (Gen.iso19111.convmethod.MERCATOR_A (α := α) : Int)) ∧ (part__6.2 = (Gen.iso19111.convmethod.MERCATOR_B (α := α) : Int))) ∨ ((part__6.1 = (Gen.iso19111.convmethod.MERCATOR_B (α := α) : Int)) ∧ (part__6.2 = (Gen.iso19111.convmethod.MERCATOR_A (α := α) : Int))) ∨ ((part__6.1 = (Gen.iso19111.convmethod.LCC_2SP (α := α) : Int)) ∧ (part__6.2 = (Gen.iso19111.convmethod.LCC_1SP (α := α) : Int)))) then
        return (Option.map (fun (converted : (Gen.iso19111.model.Conversion α)) => Gen.iso19111.model.Conversion.is_equivalent_to_with (α := α) converted other criterion) ((Gen.iso19111.convmethod.convert_to_other_method (α := α)) source self other_code)).getD false
      else
        match t'1 with
        | _ =>
          return false

@[nospecialize] def Gen.iso19111.model.Conversion.is_equivalent_to_with_source.deep {α : Type} [Num α] (n : Nat) : ∀ (self : (Gen.iso19111.model.Conversion α)) (other : (Gen.iso19111.model.Conversion α)) (source : (Gen.iso19111.model.GeodeticCRS α)) (criterion : Gen.iso19111.equiv.Equivalence), Bool :=
  match n with
  | 0 => fun self other source criterion => default
  | n + 1 => fun self other source criterion => Gen.iso19111.model.Conversion.is_equivalent_to_with_source.once (α := α) (Gen.iso19111.model.Conversion.is_equivalent_to_with_source.deep (α := α) n) self other source criterion

@[nospecialize] def Gen.iso19111.model.Conversion.is_equivalent_to_with_source {α : Type} [Num α] (self : (Gen.iso19111.model.Conversion α)) (other : (Gen.iso19111.model.Conversion α)) (source : (Gen.iso19111.model.GeodeticCRS α)) (criterion : Gen.iso19111.equiv.Equivalence) : Bool :=
  Gen.iso19111.model.Conversion.is_equivalent_to_with_source.once (α := α) (Gen.iso19111.model.Conversion.is_equivalent_to_with_source.deep (α := α) Rs.loopFuel) self other source criterion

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
