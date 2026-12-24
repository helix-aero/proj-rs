-- Written by formal/extract from src/proj_iso.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.crs.s15
import ProjModel.Gen.iso19111.factory.s02
import ProjModel.Gen.iso19111.model.s01
import ProjModel.Gen.iso19111.select.s16
import ProjModel.Gen.proj_iso.s00
import ProjModel.Gen.proj_iso.s02
import ProjModel.Gen.proj_iso.s03
import ProjModel.Gen.proj_iso.s04

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

def Gen.proj_iso.null_offset_pipeline {α : Type} [Num α] (from' : String) (to : String) (epochs : ((Option α) × (Option α))) : (Option (Gen.proj_iso.IsoPipeline α)) := do
  let t'1 ← ((Gen.iso19111.select.same_datum_noop (α := α)) from' to).toOption
  let choice := t'1
  let (source, target) := (choice.source, choice.target)
  let t'2 ← ((Gen.proj_iso.horizontal_part (α := α)) source).filter (fun (crs : (Gen.iso19111.model.Crs α)) => (Gen.proj_iso.is_horizontal (α := α)) crs)
  let source_horizontal := t'2
  let t'3 ← ((Gen.proj_iso.horizontal_part (α := α)) target).filter (fun (crs : (Gen.iso19111.model.Crs α)) => (Gen.proj_iso.is_horizontal (α := α)) crs)
  let target_horizontal := t'3
  let years := match epochs with | (some year, none) | (none, some year) => some (year, year) | (some first, some last) => some (first, last) | (none, none) => none
  let years'4 := years.filter (fun (_ : (α × α)) => !(match source_horizontal with | Gen.iso19111.model.Crs.Geographic _ | Gen.iso19111.model.Crs.Geodetic (Gen.iso19111.model.GeodeticCRS.Geographic _) => true | _ => false))
  let definition := match years'4 with | some (first, last) => (Gen.proj_iso.with_epoch_steps (α := α)) choice.definition ((Gen.proj_iso.format_year (α := α)) first, (Gen.proj_iso.format_year (α := α)) last) | none => choice.definition
  let t'5 ← ((Gen.engine.Operation.create (α := α)) definition).toOption
  let operation := t'5
  let offset := (Gen.iso19111.factory.with_epochs (α := α)) choice.operation epochs.1 epochs.2
  let (source'6, target'7) := ((Gen.proj_iso.Side.of (α := α)) source_horizontal, (Gen.proj_iso.Side.of (α := α)) target_horizontal)
  some ({ route := Gen.proj_iso.Route.Single operation, source := source'6, target := target'7, chosen := offset, reported := some ({ operation := offset, definition := definition } : (Gen.proj_iso.Reported α)), times := (Gen.proj_iso.Times.new (α := α)) epochs source'6 target'7 } : (Gen.proj_iso.IsoPipeline α))

end ProjModel
