-- Written by formal/extract from src/iso19111/wkt_import/niche.rs. Do not edit.
import ProjModel.Text
import ProjModel.Gen.iso19111.buildop
import ProjModel.Gen.iso19111.wkt_import

set_option linter.unusedVariables false
set_option maxRecDepth 100000

namespace ProjModel

namespace Gen.iso19111.wkt_import.niche

def missing {α : Type} [Num α] (keyword : String) : Gen.iso19111.model.FactoryError :=
  (Gen.iso19111.wkt_import.invalid (α := α)) ("missing " ++ keyword ++ " node")

end Gen.iso19111.wkt_import.niche

end ProjModel
