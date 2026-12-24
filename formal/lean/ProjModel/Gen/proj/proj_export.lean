-- Written by formal/extract from src/proj_export.rs. Do not edit.
import ProjModel.Base
import ProjModel.Gen.iso19111.wkt
import ProjModel.Gen.proj

set_option linter.unusedVariables false
set_option maxRecDepth 100000

namespace ProjModel

namespace Gen.proj.proj_export

def WKT_INDENT {α : Type} [Num α] : Int :=
  (4 : Int)

def convention {α : Type} [Num α] (version : Gen.proj.WktVersion) : Gen.iso19111.wkt.WktConvention :=
  match version with | Gen.proj.WktVersion.Wkt2_2015 => Gen.iso19111.wkt.WktConvention.Wkt2_2015 | Gen.proj.WktVersion.Wkt2_2015_Simplified => Gen.iso19111.wkt.WktConvention.Wkt2_2015Simplified | Gen.proj.WktVersion.Wkt2_2019 => Gen.iso19111.wkt.WktConvention.Wkt2_2019 | Gen.proj.WktVersion.Wkt2_2019_Simplified => Gen.iso19111.wkt.WktConvention.Wkt2_2019Simplified | Gen.proj.WktVersion.Wkt1_Gdal => Gen.iso19111.wkt.WktConvention.Wkt1Gdal | Gen.proj.WktVersion.Wkt1_Esri => Gen.iso19111.wkt.WktConvention.Wkt1Esri

end Gen.proj.proj_export

end ProjModel
