-- Written by formal/extract from src/proj_export.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.iso19111.wkt.s00
import ProjModel.Gen.proj.s00

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.proj.proj_export.convention {α : Type} [Num α] (version : Gen.proj.WktVersion) : Gen.iso19111.wkt.WktConvention :=
  match version with | Gen.proj.WktVersion.Wkt2_2015 => Gen.iso19111.wkt.WktConvention.Wkt2_2015 | Gen.proj.WktVersion.Wkt2_2015_Simplified => Gen.iso19111.wkt.WktConvention.Wkt2_2015Simplified | Gen.proj.WktVersion.Wkt2_2019 => Gen.iso19111.wkt.WktConvention.Wkt2_2019 | Gen.proj.WktVersion.Wkt2_2019_Simplified => Gen.iso19111.wkt.WktConvention.Wkt2_2019Simplified | Gen.proj.WktVersion.Wkt1_Gdal => Gen.iso19111.wkt.WktConvention.Wkt1Gdal | Gen.proj.WktVersion.Wkt1_Esri => Gen.iso19111.wkt.WktConvention.Wkt1Esri

end ProjModel
