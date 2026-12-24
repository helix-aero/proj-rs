-- Written by formal/extract from src/iso19111/esri_parammap.rs. Do not edit.
import ProjModel.Base
import ProjModel.Gen.iso19111.parammap

set_option linter.unusedVariables false
set_option maxRecDepth 100000

namespace ProjModel

namespace Gen.iso19111.esri_parammap

inductive EsriParam where
  | Value (esri_name : String) (wkt2_name : String) (epsg_code : Int)
  | Fixed (esri_name : String) (text : String)
  | Defaulted (esri_name : String) (wkt2_name : String) (epsg_code : Int) (text : String)
deriving Inhabited, Repr, DecidableEq

structure EsriChoice where
  name : String
  params : (Array Gen.iso19111.esri_parammap.EsriParam)
deriving Inhabited, Repr, DecidableEq

structure EsriImportedParam (α : Type) where
  name : String
  epsg_code : Int
  value : α
deriving Inhabited

structure EsriImported (α : Type) where
  method_name : String
  epsg_code : Int
  conversion_name : String
  parameters : (Array (Gen.iso19111.esri_parammap.EsriImportedParam α))
deriving Inhabited

structure EsriMethod where
  esri_name : String
  wkt2_name : String
  epsg_code : Int
  params : (Array Gen.iso19111.esri_parammap.EsriParam)
deriving Inhabited, Repr, DecidableEq

def EsriParam.defaulted {α : Type} [Num α] (esri_name : String) (wkt2_name : String) (epsg_code : Int) (text : String) : Gen.iso19111.esri_parammap.EsriParam :=
  Gen.iso19111.esri_parammap.EsriParam.Defaulted esri_name wkt2_name epsg_code text

def EsriParam.fixed {α : Type} [Num α] (esri_name : String) (text : String) : Gen.iso19111.esri_parammap.EsriParam :=
  Gen.iso19111.esri_parammap.EsriParam.Fixed esri_name text

def EsriParam.value {α : Type} [Num α] (esri_name : String) (wkt2_name : String) (epsg_code : Int) : Gen.iso19111.esri_parammap.EsriParam :=
  Gen.iso19111.esri_parammap.EsriParam.Value esri_name wkt2_name epsg_code

inductive EsriRowChoice where
  | Guessed
  | AnyScore
deriving Inhabited, Repr, DecidableEq
def EsriRowChoice.toIdx : EsriRowChoice → Int
  | .Guessed => 0
  | .AnyScore => 1

inductive ReferenceSurface where
  | Sphere
  | Ellipsoid
deriving Inhabited, Repr, DecidableEq
def ReferenceSurface.toIdx : ReferenceSurface → Int
  | .Sphere => 0
  | .Ellipsoid => 1

structure RowScore where
  hits : Int
  misses : Int
deriving Inhabited, Repr, DecidableEq

def esri_param_name {α : Type} [Num α] (param : Gen.iso19111.esri_parammap.EsriParam) : String :=
  match param with | Gen.iso19111.esri_parammap.EsriParam.Value esri_name _ _ | Gen.iso19111.esri_parammap.EsriParam.Fixed esri_name _ | Gen.iso19111.esri_parammap.EsriParam.Defaulted esri_name _ _ _ => esri_name

def spherical_or_ellipsoidal {α : Type} [Num α] (method : Gen.iso19111.parammap.MethodMap) (surface : Gen.iso19111.esri_parammap.ReferenceSurface) : Gen.iso19111.parammap.MethodMap := Id.run do
  let sphere := match surface with | Gen.iso19111.esri_parammap.ReferenceSurface.Sphere => true | _ => false
  let mut t'1 : Int := default
  match method.epsg_code with
  | 9834 | 9835 =>
    if sphere = true then
      t'1 := (9834 : Int)
    else
      t'1 := (9835 : Int)
  | 1027 | 9820 =>
    if sphere = true then
      t'1 := (1027 : Int)
    else
      t'1 := (9820 : Int)
  | 1028 | 1029 =>
    if sphere = true then
      t'1 := (1029 : Int)
    else
      t'1 := (1028 : Int)
  | _ =>
    return method
  let code := t'1
  return ((Gen.iso19111.parammap.method_by_code (α := α)) code).getD method

def wkt2_link {α : Type} [Num α] (param : Gen.iso19111.esri_parammap.EsriParam) : (Option (String × String)) :=
  match param with | Gen.iso19111.esri_parammap.EsriParam.Value esri_name wkt2_name _ | Gen.iso19111.esri_parammap.EsriParam.Defaulted esri_name wkt2_name _ _ => some (esri_name, wkt2_name) | Gen.iso19111.esri_parammap.EsriParam.Fixed _ _ => none

end Gen.iso19111.esri_parammap

end ProjModel
