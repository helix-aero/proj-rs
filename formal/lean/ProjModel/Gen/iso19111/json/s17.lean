-- Written by formal/extract from src/iso19111/json.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.crs.s15
import ProjModel.Gen.errno
import ProjModel.Gen.iso19111.buildop.s00
import ProjModel.Gen.iso19111.factory.s03
import ProjModel.Gen.iso19111.json.s00
import ProjModel.Gen.iso19111.json.s02
import ProjModel.Gen.iso19111.json.s04
import ProjModel.Gen.iso19111.json.s09
import ProjModel.Gen.iso19111.model.s00
import ProjModel.Gen.iso19111.model.s01
import ProjModel.Gen.iso19111.model.s03
import ProjModel.Gen.iso19111.model.s05
import ProjModel.Gen.iso19111.model.s16
import ProjModel.Gen.iso19111.projstring.s16

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

set_option genInjectivity false in
set_option genSizeOf false in
structure Gen.iso19111.json.write_concatenated.Cycle (α : Type) [Num α] where
  iso19111_json_write_concatenated : ∀ (writer : Gen.iso19111.json.Writer) (operation : (Gen.iso19111.model.ConcatenatedOperation α)) (db : (Gen.iso19111.factory.DatabaseContext α)) (place : Gen.iso19111.json.Place), (Except Gen.iso19111.model.FactoryError Gen.iso19111.json.Writer)
  iso19111_json_write_operation : ∀ (writer : Gen.iso19111.json.Writer) (operation : (Gen.iso19111.model.CoordinateOperation α)) (db : (Gen.iso19111.factory.DatabaseContext α)) (place : Gen.iso19111.json.Place), (Except Gen.iso19111.model.FactoryError Gen.iso19111.json.Writer)
  iso19111_json_write_operation_component : ∀ (writer : Gen.iso19111.json.Writer) (operation : (Gen.iso19111.model.CoordinateOperation α)) (db : (Gen.iso19111.factory.DatabaseContext α)) (parent : Gen.iso19111.json.Chain), (Except Gen.iso19111.model.FactoryError Gen.iso19111.json.Writer)

@[nospecialize] def Gen.iso19111.json.write_concatenated.once {α : Type} [Num α] (rec' : Unit → Gen.iso19111.json.write_concatenated.Cycle α) (writer : Gen.iso19111.json.Writer) (operation : (Gen.iso19111.model.ConcatenatedOperation α)) (db : (Gen.iso19111.factory.DatabaseContext α)) (place : Gen.iso19111.json.Place) : (Except Gen.iso19111.model.FactoryError Gen.iso19111.json.Writer) := do
  let mut writer := writer
  let t'2 := Gen.iso19111.json.Writer.key (α := α) writer "type"
  writer := t'2
  let t'4 := Gen.iso19111.json.Writer.string (α := α) writer "ConcatenatedOperation"
  writer := t'4
  let t'6 := Gen.iso19111.json.write_name (α := α) writer (Gen.iso19111.model.ConcatenatedOperation.name (α := α) operation)
  writer := t'6
  let t'7 ← Rs.okOr (Gen.iso19111.model.ConcatenatedOperation.crs_pair (α := α) operation) (Gen.iso19111.model.FactoryError.Format "concatenated operation has no CRS pair")
  let (source, target) := t'7
  let t'9 := Gen.iso19111.json.Writer.key (α := α) writer "source_crs"
  writer := t'9
  let t'11 ← Gen.iso19111.json.write_component (α := α) writer source db place.chain Gen.iso19111.json.Allow.Asked
  writer := t'11
  let t'13 := Gen.iso19111.json.Writer.key (α := α) writer "target_crs"
  writer := t'13
  let t'15 ← Gen.iso19111.json.write_component (α := α) writer target db place.chain Gen.iso19111.json.Allow.Asked
  writer := t'15
  let t'17 := Gen.iso19111.json.Writer.key (α := α) writer "steps"
  writer := t'17
  let t'19 := Gen.iso19111.json.Writer.start_array (α := α) writer
  writer := t'19
  for step in Gen.iso19111.model.ConcatenatedOperation.steps' (α := α) operation do
    let t'21 ← (rec' ()).iso19111_json_write_operation_component writer (Gen.iso19111.model.ConcatenatedStep.oriented_operation (α := α) step) db place.chain
    writer := t'21
  let t'23 := Gen.iso19111.json.Writer.end_array (α := α) writer
  writer := t'23
  match Gen.iso19111.model.ConcatenatedOperation.accuracy_text' (α := α) operation with
  | some text =>
    let t'26 := Gen.iso19111.json.Writer.key (α := α) writer "accuracy"
    writer := t'26
    let t'28 := Gen.iso19111.json.Writer.string (α := α) writer text
    writer := t'28
  | _ =>
    pure ()
  let t'31 := Gen.iso19111.json.write_base (α := α) writer operation.identified place db
  writer := t'31
  return writer

@[nospecialize] def Gen.iso19111.json.write_operation.once {α : Type} [Num α] (rec' : Unit → Gen.iso19111.json.write_concatenated.Cycle α) (writer : Gen.iso19111.json.Writer) (operation : (Gen.iso19111.model.CoordinateOperation α)) (db : (Gen.iso19111.factory.DatabaseContext α)) (place : Gen.iso19111.json.Place) : (Except Gen.iso19111.model.FactoryError Gen.iso19111.json.Writer) := do
  let mut writer := writer
  match operation with
  | Gen.iso19111.model.CoordinateOperation.Conversion conversion =>
    let t'3 := Gen.iso19111.json.Writer.key (α := α) writer "type"
    writer := t'3
    let t'5 := Gen.iso19111.json.Writer.string (α := α) writer "Conversion"
    writer := t'5
    let t'7 := Gen.iso19111.json.write_conversion_members (α := α) writer conversion db place
    writer := t'7
    return writer
  | Gen.iso19111.model.CoordinateOperation.Transformation transformation =>
    let t'11 := Gen.iso19111.json.write_transformation (α := α) writer transformation db place
    match t'11 with
    | .ok t'10 =>
      writer := t'10
    | .error _ => pure ()
    Except.map (fun _ => ()) t'11
    return writer
  | Gen.iso19111.model.CoordinateOperation.Concatenated concatenated =>
    let t'13 ← Gen.iso19111.model.ConcatenatedOperation.proj_based_transformation (α := α) concatenated
    match t'13 with
    | some transformation =>
      let t'16 := Gen.iso19111.json.write_transformation (α := α) writer transformation db place
      match t'16 with
      | .ok t'15 =>
        writer := t'15
      | .error _ => pure ()
      Except.map (fun _ => ()) t'16
      return writer
    | _ =>
      pure ()
    let t'19 := (rec' ()).iso19111_json_write_concatenated writer concatenated db place
    match t'19 with
    | .ok t'18 =>
      writer := t'18
    | .error _ => pure ()
    Except.map (fun _ => ()) t'19
    return writer

@[nospecialize] def Gen.iso19111.json.write_operation_component.once {α : Type} [Num α] (rec' : Unit → Gen.iso19111.json.write_concatenated.Cycle α) (writer : Gen.iso19111.json.Writer) (operation : (Gen.iso19111.model.CoordinateOperation α)) (db : (Gen.iso19111.factory.DatabaseContext α)) (parent : Gen.iso19111.json.Chain) : (Except Gen.iso19111.model.FactoryError Gen.iso19111.json.Writer) := do
  let mut writer := writer
  let place := (Gen.iso19111.json.Place.inside (α := α)) parent ((Gen.iso19111.json.operation_ident (α := α)) operation) Gen.iso19111.json.Allow.Asked
  let t'2 := Gen.iso19111.json.Writer.start_object (α := α) writer
  writer := t'2
  let t'4 ← (rec' ()).iso19111_json_write_operation writer operation db place
  writer := t'4
  let t'6 := Gen.iso19111.json.Writer.end_object (α := α) writer
  writer := t'6
  return writer

@[nospecialize] def Gen.iso19111.json.write_concatenated.deep {α : Type} [Num α] (n : Nat) : Unit → Gen.iso19111.json.write_concatenated.Cycle α :=
  match n with
  | 0 => fun _ => {
      iso19111_json_write_concatenated := fun writer operation db place => default
      iso19111_json_write_operation := fun writer operation db place => default
      iso19111_json_write_operation_component := fun writer operation db parent => default
    }
  | n + 1 => fun _ => {
      iso19111_json_write_concatenated := fun writer operation db place => Gen.iso19111.json.write_concatenated.once (α := α) (Gen.iso19111.json.write_concatenated.deep (α := α) n) writer operation db place
      iso19111_json_write_operation := fun writer operation db place => Gen.iso19111.json.write_operation.once (α := α) (Gen.iso19111.json.write_concatenated.deep (α := α) n) writer operation db place
      iso19111_json_write_operation_component := fun writer operation db parent => Gen.iso19111.json.write_operation_component.once (α := α) (Gen.iso19111.json.write_concatenated.deep (α := α) n) writer operation db parent
    }

@[nospecialize] def Gen.iso19111.json.write_concatenated {α : Type} [Num α] (writer : Gen.iso19111.json.Writer) (operation : (Gen.iso19111.model.ConcatenatedOperation α)) (db : (Gen.iso19111.factory.DatabaseContext α)) (place : Gen.iso19111.json.Place) : (Except Gen.iso19111.model.FactoryError Gen.iso19111.json.Writer) :=
  Gen.iso19111.json.write_concatenated.once (α := α) (Gen.iso19111.json.write_concatenated.deep (α := α) Rs.loopFuel) writer operation db place

@[nospecialize] def Gen.iso19111.json.write_operation {α : Type} [Num α] (writer : Gen.iso19111.json.Writer) (operation : (Gen.iso19111.model.CoordinateOperation α)) (db : (Gen.iso19111.factory.DatabaseContext α)) (place : Gen.iso19111.json.Place) : (Except Gen.iso19111.model.FactoryError Gen.iso19111.json.Writer) :=
  Gen.iso19111.json.write_operation.once (α := α) (Gen.iso19111.json.write_concatenated.deep (α := α) Rs.loopFuel) writer operation db place

@[nospecialize] def Gen.iso19111.json.write_operation_component {α : Type} [Num α] (writer : Gen.iso19111.json.Writer) (operation : (Gen.iso19111.model.CoordinateOperation α)) (db : (Gen.iso19111.factory.DatabaseContext α)) (parent : Gen.iso19111.json.Chain) : (Except Gen.iso19111.model.FactoryError Gen.iso19111.json.Writer) :=
  Gen.iso19111.json.write_operation_component.once (α := α) (Gen.iso19111.json.write_concatenated.deep (α := α) Rs.loopFuel) writer operation db parent

@[nospecialize] def Gen.iso19111.json.proj_based_operation_of_text {α : Type} [Num α] (text : String) : (Option (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateOperation α))) := Id.run do
  let text'1 := Rs.trim text
  let bare := (Rs.stripPrefix text'1 (Rs.pChar '+')).getD text'1
  let proj_string := ((Rs.startsWith bare (Rs.pStr "proj=")) || (Rs.contains text'1 (Rs.pStr " +proj="))) || (Rs.contains text'1 (Rs.pStr " proj="))
  let operation_despite_type := fun (_ : Unit) => (Rs.contains text'1 (Rs.pStr "proj=pipeline")) && ((Gen.iso19111.projstring.pipeline_reads_as_operation (α := α)) text'1)
  if ((¬ (proj_string = true)) ∨ ((Rs.contains text'1 (Rs.pStr "init=")) = true)) ∨ (((Rs.contains text'1 (Rs.pStr "type=crs")) = true) ∧ (¬ ((operation_despite_type ()) = true))) then
    return none
  match (Gen.iso19111.projstring.proj_string_refusal (α := α)) text'1 with
  | some (code, refusal) =>
    if code ≠ (Gen.errno.PROJ_ERR_INVALID_OP_FILE_NOT_FOUND_OR_INVALID (α := α) : Int) then
      return some (.error (Gen.iso19111.model.FactoryError.Invalid refusal))
  | _ =>
    pure ()
  return some (Except.map Gen.iso19111.model.CoordinateOperation.Conversion ((Gen.iso19111.model.Conversion.create_proj_based (α := α)) (Gen.iso19111.buildop.OpProps.new (α := α)) text'1))

end ProjModel
