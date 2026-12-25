-- Written by formal/extract from src/api/crs.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.api.crs.s00
import ProjModel.Gen.iso19111.wkt.s00

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.api.crs.WktVersion.convention {α : Type} [Num α] (self : Gen.api.crs.WktVersion) : Gen.iso19111.wkt.WktConvention :=
  match self with | Gen.api.crs.WktVersion.Wkt2015 => Gen.iso19111.wkt.WktConvention.Wkt2_2015 | Gen.api.crs.WktVersion.Wkt2015Simplified => Gen.iso19111.wkt.WktConvention.Wkt2_2015Simplified | Gen.api.crs.WktVersion.Wkt2019 => Gen.iso19111.wkt.WktConvention.Wkt2_2019 | Gen.api.crs.WktVersion.Wkt2019Simplified => Gen.iso19111.wkt.WktConvention.Wkt2_2019Simplified | Gen.api.crs.WktVersion.Wkt1Gdal => Gen.iso19111.wkt.WktConvention.Wkt1Gdal | Gen.api.crs.WktVersion.Wkt1Esri => Gen.iso19111.wkt.WktConvention.Wkt1Esri

end ProjModel
