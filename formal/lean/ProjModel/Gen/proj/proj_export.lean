-- Written by formal/extract from src/proj_export.rs. Do not edit.
import ProjModel.Text
import ProjModel.Gen.context
import ProjModel.Gen.iso19111.wkt
import ProjModel.Gen.proj

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

inductive Gen.proj.proj_export.Exportable (α : Type) where
  | Crs (f0 : (Gen.iso19111.model.Crs α))
  | Operation (f0 : (Gen.iso19111.model.CoordinateOperation α))
deriving Inhabited

def Gen.proj.proj_export.WKT_INDENT {α : Type} [Num α] : Int :=
  (4 : Int)

def Gen.proj.proj_export.convention {α : Type} [Num α] (version : Gen.proj.WktVersion) : Gen.iso19111.wkt.WktConvention :=
  match version with | Gen.proj.WktVersion.Wkt2_2015 => Gen.iso19111.wkt.WktConvention.Wkt2_2015 | Gen.proj.WktVersion.Wkt2_2015_Simplified => Gen.iso19111.wkt.WktConvention.Wkt2_2015Simplified | Gen.proj.WktVersion.Wkt2_2019 => Gen.iso19111.wkt.WktConvention.Wkt2_2019 | Gen.proj.WktVersion.Wkt2_2019_Simplified => Gen.iso19111.wkt.WktConvention.Wkt2_2019Simplified | Gen.proj.WktVersion.Wkt1_Gdal => Gen.iso19111.wkt.WktConvention.Wkt1Gdal | Gen.proj.WktVersion.Wkt1_Esri => Gen.iso19111.wkt.WktConvention.Wkt1Esri

def Gen.proj.proj_export.has_crs_token {α : Type} [Num α] (definition : String) : Bool :=
  (Rs.words definition).any (fun (token : String) => (let bare := (Rs.stripPrefix token (Rs.pChar '+')).getD token; decide (bare = "type=crs")))

end ProjModel
