-- Written by formal/extract from src/proj_info.rs. Do not edit.
import ProjModel.Base

set_option linter.unusedVariables false
set_option maxRecDepth 100000

namespace ProjModel

namespace Gen.proj_info

def OPERATION_DESCRIPTION {α : Type} [Num α] : String :=
  "PROJ-based coordinate operation"

def PROJ_DATUMS {α : Type} [Num α] : (Array (String × String × String)) :=
  #[("WGS84", "towgs84=0,0,0", "WGS84"), ("GGRS87", "towgs84=-199.87,74.79,246.62", "GRS80"), ("NAD83", "towgs84=0,0,0", "GRS80"), ("NAD27", "nadgrids=@conus,@alaska,@ntv2_0.gsb,@ntv1_can.dat", "clrk66"), ("potsdam", "nadgrids=@BETA2007.gsb", "bessel"), ("carthage", "towgs84=-263.0,6.0,431.0", "clrk80ign"),
    ("hermannskogel", "towgs84=577.326,90.129,463.919,5.137,1.474,5.297,2.4232", "bessel"), ("ire65", "towgs84=482.530,-130.596,564.557,-1.042,-0.214,-0.631,8.15", "mod_airy"), ("nzgd49", "towgs84=59.47,-5.04,187.44,0.47,-0.1,1.024,-4.5993", "intl"), ("OSGB36", "towgs84=446.448,-125.157,542.060,0.1502,0.2470,0.8421,-20.4894", "airy")]

def has_no_defs {α : Type} [Num α] (items : (Array String)) : Bool :=
  items.any (fun (item : String) => decide (item = "no_defs"))

end Gen.proj_info

end ProjModel
