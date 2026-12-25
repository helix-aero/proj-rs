-- Written by formal/extract from src/crs.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.crs.s00
import ProjModel.Gen.crs.s01
import ProjModel.Gen.engine.s00
import ProjModel.Gen.gridpath.s05
import ProjModel.Gen.iso19111.bound_export.s05
import ProjModel.Gen.iso19111.model.s00
import ProjModel.Gen.iso19111.model.s01
import ProjModel.Gen.iso19111.model.s03
import ProjModel.Gen.network.s04
import ProjModel.Gen.outside.s00
import ProjModel.Gen.proj.s01

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.crs.init_file_section {α : Type} [Num α] (file : String) (section' : String) : (Except Gen.engine.CreateError String) := do
  let some path := (Gen.gridpath.resolve (α := α)) file
    | if (file = "nad27") ∧ (section' = "3901") then
        return "proj=lcc datum=NAD27 lon_0=-81 lat_1=34d58 lat_2=33d46 lat_0=33 x_0=609601.2192024384 y_0=0"
      throw (Gen.engine.CreateError.Unsupported "init file")
  let t'1 ← Except.mapError (fun (_ : Gen.outside.IoError) => Gen.engine.CreateError.Unsupported "init file") ((Gen.network.read_file (α := α)) path)
  let text := t'1
  (Gen.crs.init_section_from_text (α := α)) (Rs.fromUtf8Lossy text) section'

@[nospecialize] def Gen.crs.derived_projected_pipeline {α : Type} [Num α] (derived : (Gen.iso19111.model.DerivedProjectedCRS α)) : (Except Gen.proj.ProjCreateError (String × α)) := do
  let t'1 ← Except.mapError (fun (error : Gen.iso19111.model.FactoryError) => Gen.proj.ProjCreateError.ProjError ((Gen.iso19111.model.FactoryError.fmt (α := α) error "").toOption.getD "")) (Gen.iso19111.model.Crs.export_to_proj_string (α := α) (Gen.iso19111.model.Crs.Projected (Gen.iso19111.model.DerivedProjectedCRS.base_crs (α := α) derived)))
  let base := t'1
  let base'2 := (Rs.words base).filter (fun (token : String) => !(match token with | "+no_defs" | "+type=crs" => true | _ => false))
  let ellipsoid := base'2.filter (fun (token : String) => (Gen.crs.is_ellipsoid_key (α := α)) (Rs.trimStartMatches token (Rs.pChar '+')))
  let t'3 ← Except.mapError (fun (error : Gen.iso19111.model.FactoryError) => Gen.proj.ProjCreateError.ProjError ((Gen.iso19111.model.FactoryError.fmt (α := α) error "").toOption.getD "")) (Gen.iso19111.model.Conversion.export_to_proj_string (α := α) (Gen.iso19111.model.DerivedProjectedCRS.deriving_conversion (α := α) derived))
  let affine := t'3
  let t'4 ← Rs.okOr (Rs.getO (Gen.iso19111.model.CoordinateSystem.axes (α := α) (Gen.iso19111.model.DerivedProjectedCRS.coordinate_system' (α := α) derived)) 0) (Gen.proj.ProjCreateError.ProjError "a derived CRS has no axis")
  let unit := Gen.iso19111.model.UnitOfMeasure.conversion_to_si (α := α) (Gen.iso19111.model.Axis.unit' (α := α) t'4)
  let definition := "+proj=pipeline " ++ (Rs.join ellipsoid " ") ++ " +step " ++ (Rs.join base'2 " ") ++ " +step " ++ affine
  return (definition, unit)

end ProjModel
