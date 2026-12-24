-- Written by formal/extract from src/iso19111/wkt_import.rs. Do not edit.
import ProjModel.Base
import ProjModel.Gen.iso19111.buildop

set_option linter.unusedVariables false
set_option maxRecDepth 100000

namespace ProjModel

namespace Gen.iso19111.wkt_import

inductive AxisFrame where
  | Geocentric
  | Other
deriving Inhabited, Repr, DecidableEq
def AxisFrame.toIdx : AxisFrame → Int
  | .Geocentric => 0
  | .Other => 1

def BODY_RELATIVE {α : Type} [Num α] : α :=
  (0.007 : α)

def DEGREE_SI {α : Type} [Num α] : α :=
  (Num.pi : α) / (180.0 : α)

def EARTH_RADIUS {α : Type} [Num α] : α :=
  (6375000.0 : α)

inductive EnsembleBody where
  | Ellipsoid
  | Vertical
deriving Inhabited, Repr, DecidableEq
def EnsembleBody.toIdx : EnsembleBody → Int
  | .Ellipsoid => 0
  | .Vertical => 1

inductive IdConflict where
  | Unset
  | Keep
deriving Inhabited, Repr, DecidableEq
def IdConflict.toIdx : IdConflict → Int
  | .Unset => 0
  | .Keep => 1

inductive NameInNode where
  | Present
  | Absent
deriving Inhabited, Repr, DecidableEq
def NameInNode.toIdx : NameInNode → Int
  | .Present => 0
  | .Absent => 1

inductive ParameterSyntax where
  | Wkt
  | Abridged
deriving Inhabited, Repr, DecidableEq
def ParameterSyntax.toIdx : ParameterSyntax → Int
  | .Wkt => 0
  | .Abridged => 1

inductive PolarVariant where
  | A
  | B
deriving Inhabited, Repr, DecidableEq
def PolarVariant.toIdx : PolarVariant → Int
  | .A => 0
  | .B => 1

structure Props (α : Type) where
  name : String
  identifiers : (Array Gen.iso19111.model.Identifier)
  remarks : String
  deprecated : Bool
  domains : (Array (Gen.iso19111.model.ObjectDomain α))
  version : (Option String)
  extension_proj4 : String
deriving Inhabited

def REL_UNIT {α : Type} [Num α] : α :=
  (1.0e-10 : α)

def US_FOOT {α : Type} [Num α] : α :=
  (12.0 : α) / (39.37 : α)

inductive WktDialect where
  | Wkt1Gdal
  | Wkt1Esri
  | Wkt2_2015
  | Wkt2_2019
  | NotWkt
deriving Inhabited, Repr, DecidableEq
def WktDialect.toIdx : WktDialect → Int
  | .Wkt1Gdal => 0
  | .Wkt1Esri => 1
  | .Wkt2_2015 => 2
  | .Wkt2_2019 => 3
  | .NotWkt => 4

def dms_prime_meridian {α : Type} [Num α] (name : String) : (Option (Int × α × α)) :=
  (let TABLE : (Array (String × Int × α × α)) := #[("Lisbon", (-9 : Int), (7.0 : α), (54.862 : α)), ("Bogota", (-74 : Int), (4.0 : α), (51.3 : α)), ("Madrid", (-3 : Int), (41.0 : α), (14.55 : α)), ("Rome", (12 : Int), (27.0 : α), (8.4 : α)), ("Bern", (7 : Int), (26.0 : α), (22.5 : α)), ("Jakarta", (106 : Int), (48.0 : α), (27.79 : α)),
    ("Ferro", (-17 : Int), (40.0 : α), (0.0 : α)), ("Brussels", (4 : Int), (22.0 : α), (4.71 : α)), ("Stockholm", (18 : Int), (3.0 : α), (29.8 : α)), ("Athens", (23 : Int), (42.0 : α), (58.815 : α)), ("Oslo", (10 : Int), (43.0 : α), (22.5 : α)), ("Paris RGS", (2 : Int), (20.0 : α), (13.95 : α)),
    ("Paris_RGS", (2 : Int), (20.0 : α), (13.95 : α))]; Option.map (fun ((_, degrees, minutes, seconds) : (String × Int × α × α)) => (degrees, minutes, seconds)) (TABLE.find? (fun ((entry, _, _, _) : (String × Int × α × α)) => decide (entry = name))))

def gdal_hardcoded_geoid {α : Type} [Num α] (name : String) : Bool :=
  (decide (name = "g2003conus.gtx,g2003alaska.gtx,g2003h01.gtx,g2003p01.gtx")) || (decide (name = "g2012a_conus.gtx,g2012a_alaska.gtx,g2012a_guam.gtx,g2012a_hawaii.gtx,g2012a_puertorico.gtx,g2012a_samoa.gtx"))

def parameter {α : Type} [Num α] (name : String) (code : String) (value : α) (unit : (Gen.iso19111.model.UnitOfMeasure α)) : (Gen.iso19111.model.Parameter α) :=
  ({ name := name, code_space := "EPSG", code := code, value := Gen.iso19111.model.ParameterValue.Measure ({ value := value, unit := unit } : (Gen.iso19111.model.Measure α)) } : (Gen.iso19111.model.Parameter α))

def helmert_parameters {α : Type} [Num α] (values : (Array α)) : (Array (Gen.iso19111.model.Parameter α)) :=
  (let names := #[("X-axis translation", "8605", Gen.iso19111.model.UnitKind.Linear), ("Y-axis translation", "8606", Gen.iso19111.model.UnitKind.Linear), ("Z-axis translation", "8607", Gen.iso19111.model.UnitKind.Linear), ("X-axis rotation", "8608", Gen.iso19111.model.UnitKind.Angular), ("Y-axis rotation", "8609", Gen.iso19111.model.UnitKind.Angular), ("Z-axis rotation", "8610", Gen.iso19111.model.UnitKind.Angular), ("Scale difference", "8611", Gen.iso19111.model.UnitKind.Scale)]; (values.zip names).map (fun ((value, (name, code, kind)) : (α × (String × String × Gen.iso19111.model.UnitKind))) => (let unit := match kind with | Gen.iso19111.model.UnitKind.Linear => Gen.iso19111.model.UnitOfMeasure.metre (α := α) | Gen.iso19111.model.UnitKind.Angular => ({ name := "arc-second", factor := (Gen.iso19111.wkt_import.DEGREE_SI (α := α) : α) / (3600.0 : α), kind := Gen.iso19111.model.UnitKind.Angular, code_space := "EPSG", code := "9104" } : (Gen.iso19111.model.UnitOfMeasure α)) | _ => ({ name := "parts per million", factor := (1.0e-6 : α), kind := Gen.iso19111.model.UnitKind.Scale, code_space := "EPSG", code := "9202" } : (Gen.iso19111.model.UnitOfMeasure α)); (Gen.iso19111.wkt_import.parameter (α := α)) name code value unit)))

def is_interpolation_code_parameter {α : Type} [Num α] (props : (Gen.iso19111.wkt_import.Props α)) : Bool :=
  ((decide (props.name = "EPSG code for Interpolation CRS")) || (decide (props.name = "EPSG code for Horizontal CRS"))) || ((Option.map (fun (id' : Gen.iso19111.model.Identifier) => (decide (id'.code_space = "EPSG")) && (match id'.code with | "1048" | "1037" => true | _ => false)) (props.identifiers[0]?)).getD false)

def is_interpolation_parameter {α : Type} [Num α] (parameter : (Gen.iso19111.model.Parameter α)) : Bool :=
  (((decide ((Gen.iso19111.model.Parameter.name' (α := α) parameter) = "EPSG code for Interpolation CRS")) || (decide ((Gen.iso19111.model.Parameter.code' (α := α) parameter) = "1048"))) || (decide ((Gen.iso19111.model.Parameter.name' (α := α) parameter) = "EPSG code for Horizontal CRS"))) || (decide ((Gen.iso19111.model.Parameter.code' (α := α) parameter) = "1037"))

def is_one_measure {α : Type} [Num α] (parameter : (Gen.iso19111.model.Parameter α)) : Bool :=
  match parameter.value with | Gen.iso19111.model.ParameterValue.Measure measure => (decide (Num.eq measure.value (1.0 : α))) | _ => false

def non_zero_measure {α : Type} [Num α] (parameter : (Gen.iso19111.model.Parameter α)) : Bool :=
  match parameter.value with | Gen.iso19111.model.ParameterValue.Measure measure => (decide (¬ Num.eq measure.value (0.0 : α))) | _ => false

def units_close {α : Type} [Num α] (left : (Gen.iso19111.model.UnitOfMeasure α)) (right : (Gen.iso19111.model.UnitOfMeasure α)) : Bool :=
  (let scale := Num.max (Num.max (Num.abs (Gen.iso19111.model.UnitOfMeasure.conversion_to_si (α := α) left)) (Num.abs (Gen.iso19111.model.UnitOfMeasure.conversion_to_si (α := α) right))) (1.0 : α); decide ((Num.abs ((Gen.iso19111.model.UnitOfMeasure.conversion_to_si (α := α) left) - (Gen.iso19111.model.UnitOfMeasure.conversion_to_si (α := α) right))) ≤ ((1.0e-10 : α) * scale)))

end Gen.iso19111.wkt_import

end ProjModel
