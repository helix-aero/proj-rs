-- Written by formal/extract from src/projections/models/tinshift.rs. Do not edit.
import ProjModel.Base
import ProjModel.Gen.engine

set_option linter.unusedVariables false
set_option maxRecDepth 100000

namespace ProjModel

namespace Gen.projections.models.tinshift

def keys {α : Type} [Num α] : (Array String) :=
  #["file"]

def EPS {α : Type} [Num α] : α :=
  (1.0e-10 : α)

inductive Fallback where
  | None
  | NearestSide
  | NearestCentroid
deriving Inhabited, Repr, DecidableEq
def Fallback.toIdx : Fallback → Int
  | .None => 0
  | .NearestSide => 1
  | .NearestCentroid => 2

inductive FallbackStrategy where
  | None
  | NearestSide
  | NearestCentroid
deriving Inhabited, Repr, DecidableEq
def FallbackStrategy.toIdx : FallbackStrategy → Int
  | .None => 0
  | .NearestSide => 1
  | .NearestCentroid => 2

structure Header where
  file_type : String
  format_version : String
  input_crs : String
  output_crs : String
deriving Inhabited, Repr, DecidableEq

structure Tin (α : Type) where
  header : Gen.projections.models.tinshift.Header
  horizontal : Bool
  vertical : Bool
  columns : Int
  vertices : (Array α)
  triangles : (Array (Array Int))
  fallback : Gen.projections.models.tinshift.Fallback
deriving Inhabited

def Tin.vertex {α : Type} [Num α] (self : (Gen.projections.models.tinshift.Tin α)) (index : Int) (column : Int) : α :=
  Rs.idx self.vertices ((index * self.columns) + column)

structure TinShift (α : Type) where
  tin : (Gen.projections.models.tinshift.Tin α)
  a : α
  es : α
deriving Inhabited

def TinShift.distance_ellipsoid {α : Type} [Num α] (self : (Gen.projections.models.tinshift.TinShift α)) : (α × α) :=
  (self.a, self.es)

def TinShift.input_kind {α : Type} [Num α] (self : (Gen.projections.models.tinshift.TinShift α)) : Gen.engine.IoKind :=
  Gen.engine.IoKind.Any

def TinShift.output_kind {α : Type} [Num α] (self : (Gen.projections.models.tinshift.TinShift α)) : Gen.engine.IoKind :=
  Gen.engine.IoKind.Any

structure TinShiftFile (α : Type) where
  tin : (Gen.projections.models.tinshift.Tin α)
deriving Inhabited

structure TinShiftEvaluator (α : Type) where
  file : (Gen.projections.models.tinshift.TinShiftFile α)
deriving Inhabited

def TinShiftEvaluator.new {α : Type} [Num α] (file : (Gen.projections.models.tinshift.TinShiftFile α)) : (Gen.projections.models.tinshift.TinShiftEvaluator α) :=
  ({ file := file } : (Gen.projections.models.tinshift.TinShiftEvaluator α))

def TinShiftFile.fallback_strategy {α : Type} [Num α] (self : (Gen.projections.models.tinshift.TinShiftFile α)) : Gen.projections.models.tinshift.FallbackStrategy :=
  match self.tin.fallback with | Gen.projections.models.tinshift.Fallback.None => Gen.projections.models.tinshift.FallbackStrategy.None | Gen.projections.models.tinshift.Fallback.NearestSide => Gen.projections.models.tinshift.FallbackStrategy.NearestSide | Gen.projections.models.tinshift.Fallback.NearestCentroid => Gen.projections.models.tinshift.FallbackStrategy.NearestCentroid

def TinShiftFile.file_type {α : Type} [Num α] (self : (Gen.projections.models.tinshift.TinShiftFile α)) : String :=
  self.tin.header.file_type

def TinShiftFile.format_version {α : Type} [Num α] (self : (Gen.projections.models.tinshift.TinShiftFile α)) : String :=
  self.tin.header.format_version

def TinShiftFile.input_crs {α : Type} [Num α] (self : (Gen.projections.models.tinshift.TinShiftFile α)) : String :=
  self.tin.header.input_crs

def TinShiftFile.output_crs {α : Type} [Num α] (self : (Gen.projections.models.tinshift.TinShiftFile α)) : String :=
  self.tin.header.output_crs

structure TinShiftFileError where
deriving Inhabited, Repr, DecidableEq

def squared {α : Type} [Num α] (x1 : α) (y1 : α) (x2 : α) (y2 : α) : α :=
  (let dx := x1 - x2; let dy := y1 - y2; (dx * dx) + (dy * dy))

def dist_segment {α : Type} [Num α] (x : α) (y : α) (x1 : α) (y1 : α) (x2 : α) (y2 : α) (dist12 : α) : α :=
  (let t := (((x - x1) * (x2 - x1)) + ((y - y1) * (y2 - y1))) / dist12; if t ≤ (0.0 : α) then ((Gen.projections.models.tinshift.squared (α := α)) x y x1 y1) else (if t ≥ (1.0 : α) then ((Gen.projections.models.tinshift.squared (α := α)) x y x2 y2) else ((Gen.projections.models.tinshift.squared (α := α)) x y (x1 + (t * (x2 - x1))) (y1 + (t * (y2 - y1))))))

def lookup_fid {α : Type} [Num α] (map : (Array (Int × Int))) (fid : Int) : (Except Gen.engine.CreateError Int) :=
  Rs.okOr (Option.map (fun ((_, index) : (Int × Int)) => index) (map.find? (fun ((key, _) : (Int × Int)) => decide (key = fid)))) (Gen.engine.CreateError.IllegalValue "file")

end Gen.projections.models.tinshift

end ProjModel
