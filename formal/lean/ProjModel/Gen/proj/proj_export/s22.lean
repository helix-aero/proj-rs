-- Written by formal/extract from src/proj_export.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.iso19111.model.s00
import ProjModel.Gen.iso19111.model.s21
import ProjModel.Gen.iso19111.wkt.s00
import ProjModel.Gen.iso19111.wkt.s04
import ProjModel.Gen.proj.proj_export.s00
import ProjModel.Gen.proj.proj_export.s01
import ProjModel.Gen.proj.proj_export.s02
import ProjModel.Gen.proj.proj_export.s16
import ProjModel.Gen.proj.s00
import ProjModel.Gen.proj.s01
import ProjModel.Gen.proj.s05

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.proj.proj_export.as_wkt {α : Type} [Num α] (proj : (Gen.proj.Proj α)) (version : (Option Gen.proj.WktVersion)) (options : (Option Gen.proj.WktOptions)) : (Except Gen.proj.ProjError String) := do
  let t'1 ← Rs.okOr ((Gen.proj.proj_export.exportable_of (α := α)) proj) Gen.proj.ProjError.ExportToWkt
  let (object, db) := t'1
  let version'2 := version.getD Gen.proj.WktVersion.Wkt2_2019
  let options'3 : Gen.proj.WktOptions := options.getD default
  let mut formatter := Gen.iso19111.wkt.WktFormatter.with_database (α := α) ((Gen.iso19111.wkt.WktFormatter.create (α := α)) ((Gen.proj.proj_export.convention (α := α)) version'2)) db
  let (t'4, t'5) := Gen.iso19111.wkt.WktFormatter.set_indentation_width (α := α) formatter (options'3.indentation_width.getD (Gen.proj.proj_export.WKT_INDENT (α := α) : Int))
  formatter := t'5
  match options'3.multiline with
  | some multiline =>
    let (t'7, t'8) := Gen.iso19111.wkt.WktFormatter.set_lines (α := α) formatter (if multiline = true then Gen.iso19111.wkt.WktLines.Multi else Gen.iso19111.wkt.WktLines.Single)
    formatter := t'8
  | _ =>
    pure ()
  match options'3.output_axis with
  | none | some Gen.proj.WktOutputAxis.Auto =>
    pure ()
  | some Gen.proj.WktOutputAxis.Yes =>
    let (t'12, t'13) := Gen.iso19111.wkt.WktFormatter.set_output_axis (α := α) formatter Gen.iso19111.wkt.OutputAxisRule.Yes
    formatter := t'13
  | some Gen.proj.WktOutputAxis.No =>
    let (t'15, t'16) := Gen.iso19111.wkt.WktFormatter.set_output_axis (α := α) formatter Gen.iso19111.wkt.OutputAxisRule.No
    formatter := t'16
  match options'3.strict with
  | some strict =>
    let (t'18, t'19) := Gen.iso19111.wkt.WktFormatter.set_strictness (α := α) formatter (if strict = true then Gen.iso19111.wkt.WktStrictness.Strict else Gen.iso19111.wkt.WktStrictness.Lenient)
    formatter := t'19
  | _ =>
    pure ()
  match options'3.allow_ellipsoidal_height_as_vertical_crs with
  | some allow =>
    let (t'22, t'23) := Gen.iso19111.wkt.WktFormatter.set_ellipsoidal_height (α := α) formatter (if allow = true then Gen.iso19111.wkt.EllipsoidalHeightPolicy.AllowAsVertical else Gen.iso19111.wkt.EllipsoidalHeightPolicy.Reject)
    formatter := t'23
  | _ =>
    pure ()
  match options'3.allow_linunit_node with
  | some allow =>
    let (t'26, t'27) := Gen.iso19111.wkt.WktFormatter.set_linunit (α := α) formatter (if allow = true then Gen.iso19111.wkt.LinunitPolicy.Allow else Gen.iso19111.wkt.LinunitPolicy.Reject)
    formatter := t'27
  | _ =>
    pure ()
  let mut t'29 : (Except Gen.iso19111.model.FactoryError String) := default
  match object with
  | Gen.proj.proj_export.Exportable.Crs crs =>
    let t'33 := Gen.iso19111.model.Crs.export_to_wkt (α := α) crs formatter
    match t'33 with
    | .ok (t'31, t'32) =>
      formatter := t'32
    | .error _ => pure ()
    t'29 := Except.map (fun x => x.1) t'33
  | Gen.proj.proj_export.Exportable.Operation operation =>
    let t'37 := Gen.iso19111.model.CoordinateOperation.export_to_wkt (α := α) operation formatter
    match t'37 with
    | .ok (t'35, t'36) =>
      formatter := t'36
    | .error _ => pure ()
    t'29 := Except.map (fun x => x.1) t'37
  Except.mapError (fun (_ : Gen.iso19111.model.FactoryError) => Gen.proj.ProjError.ExportToWkt) t'29

end ProjModel
