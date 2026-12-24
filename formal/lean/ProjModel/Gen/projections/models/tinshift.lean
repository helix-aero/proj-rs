-- Written by formal/extract from src/projections/models/tinshift.rs. Do not edit.
import ProjModel.Text
import ProjModel.Gen.context
import ProjModel.Gen.projections.models.json

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

def Gen.projections.models.tinshift.keys {α : Type} [Num α] : (Array String) :=
  #["file"]

def Gen.projections.models.tinshift.EPS {α : Type} [Num α] : α :=
  (1.0e-10 : α)

inductive Gen.projections.models.tinshift.Fallback where
  | None
  | NearestSide
  | NearestCentroid
deriving Inhabited, Repr, DecidableEq
def Gen.projections.models.tinshift.Fallback.toIdx : Gen.projections.models.tinshift.Fallback → Int
  | .None => 0
  | .NearestSide => 1
  | .NearestCentroid => 2

inductive Gen.projections.models.tinshift.FallbackStrategy where
  | None
  | NearestSide
  | NearestCentroid
deriving Inhabited, Repr, DecidableEq
def Gen.projections.models.tinshift.FallbackStrategy.toIdx : Gen.projections.models.tinshift.FallbackStrategy → Int
  | .None => 0
  | .NearestSide => 1
  | .NearestCentroid => 2

structure Gen.projections.models.tinshift.Header where
  file_type : String
  format_version : String
  input_crs : String
  output_crs : String
deriving Inhabited, Repr, DecidableEq

structure Gen.projections.models.tinshift.Tin (α : Type) where
  header : Gen.projections.models.tinshift.Header
  horizontal : Bool
  vertical : Bool
  columns : Int
  vertices : (Array α)
  triangles : (Array (Array Int))
  fallback : Gen.projections.models.tinshift.Fallback
deriving Inhabited

def Gen.projections.models.tinshift.Tin.vertex {α : Type} [Num α] (self : (Gen.projections.models.tinshift.Tin α)) (index : Int) (column : Int) : α :=
  Rs.idx self.vertices ((index * self.columns) + column)

def Gen.projections.models.tinshift.barycentric {α : Type} [Num α] (tin : (Gen.projections.models.tinshift.Tin α)) (triangle : (Array Int)) (col_x : Int) (col_y : Int) (x : α) (y : α) (inside : Bool) : (Option (α × α × α)) := Id.run do
  let t'1 := triangle
  let i1 := Rs.idx t'1 0
  let i2 := Rs.idx t'1 1
  let i3 := Rs.idx t'1 2
  let x1 := Gen.projections.models.tinshift.Tin.vertex (α := α) tin i1 col_x
  let y1 := Gen.projections.models.tinshift.Tin.vertex (α := α) tin i1 col_y
  let x2 := Gen.projections.models.tinshift.Tin.vertex (α := α) tin i2 col_x
  let y2 := Gen.projections.models.tinshift.Tin.vertex (α := α) tin i2 col_y
  let x3 := Gen.projections.models.tinshift.Tin.vertex (α := α) tin i3 col_x
  let y3 := Gen.projections.models.tinshift.Tin.vertex (α := α) tin i3 col_y
  let det := ((y2 - y3) * (x1 - x3)) + ((x3 - x2) * (y1 - y3))
  if (Num.abs det) < (Gen.projections.models.tinshift.EPS (α := α) : α) then
    return none
  let l1 := (((y2 - y3) * (x - x3)) + ((x3 - x2) * (y - y3))) / det
  let l2 := (((y3 - y1) * (x - x3)) + ((x1 - x3) * (y - y3))) / det
  let l3 := ((1.0 : α) - l1) - l2
  if (inside = true) ∧ (¬ (((((l1 ≥ (-(Gen.projections.models.tinshift.EPS (α := α) : α))) ∧ (l1 ≤ ((1.0 : α) + (Gen.projections.models.tinshift.EPS (α := α) : α)))) ∧ (l2 ≥ (-(Gen.projections.models.tinshift.EPS (α := α) : α)))) ∧ (l2 ≤ ((1.0 : α) + (Gen.projections.models.tinshift.EPS (α := α) : α)))) ∧ (l3 ≥ (0.0 : α)))) then
    return none
  return some (l1, l2, l3)

def Gen.projections.models.tinshift.squared {α : Type} [Num α] (x1 : α) (y1 : α) (x2 : α) (y2 : α) : α :=
  (let dx := x1 - x2; let dy := y1 - y2; (dx * dx) + (dy * dy))

def Gen.projections.models.tinshift.dist_segment {α : Type} [Num α] (x : α) (y : α) (x1 : α) (y1 : α) (x2 : α) (y2 : α) (dist12 : α) : α :=
  (let t := (((x - x1) * (x2 - x1)) + ((y - y1) * (y2 - y1))) / dist12; if t ≤ (0.0 : α) then ((Gen.projections.models.tinshift.squared (α := α)) x y x1 y1) else (if t ≥ (1.0 : α) then ((Gen.projections.models.tinshift.squared (α := α)) x y x2 y2) else ((Gen.projections.models.tinshift.squared (α := α)) x y (x1 + (t * (x2 - x1))) (y1 + (t * (y2 - y1))))))

def Gen.projections.models.tinshift.find_triangle {α : Type} [Num α] (tin : (Gen.projections.models.tinshift.Tin α)) (x : α) (y : α) (forward : Bool) : (Option (α × α × α × (Array Int))) := do
  let col_x := if (tin.horizontal = true) ∧ (¬ (forward = true)) then (2 : Int) else (0 : Int)
  let col_y := if (tin.horizontal = true) ∧ (¬ (forward = true)) then (3 : Int) else (1 : Int)
  for triangle in tin.triangles do
    match (Gen.projections.models.tinshift.barycentric (α := α)) tin triangle col_x col_y x y true with
    | .some (l1, l2, l3) =>
      return (← some (l1, l2, l3, triangle))
    | _ =>
      pure ()
  if tin.fallback = Gen.projections.models.tinshift.Fallback.None then
    return (← none)
  let mut best_d2 := (Num.infinity : α)
  let mut best : (Option (Array Int)) := none
  for triangle in tin.triangles do
    let t'1 := triangle
    let i1 := Rs.idx t'1 0
    let i2 := Rs.idx t'1 1
    let i3 := Rs.idx t'1 2
    let x1 := Gen.projections.models.tinshift.Tin.vertex (α := α) tin i1 col_x
    let y1 := Gen.projections.models.tinshift.Tin.vertex (α := α) tin i1 col_y
    let x2 := Gen.projections.models.tinshift.Tin.vertex (α := α) tin i2 col_x
    let y2 := Gen.projections.models.tinshift.Tin.vertex (α := α) tin i2 col_y
    let x3 := Gen.projections.models.tinshift.Tin.vertex (α := α) tin i3 col_x
    let y3 := Gen.projections.models.tinshift.Tin.vertex (α := α) tin i3 col_y
    let dist12 := (Gen.projections.models.tinshift.squared (α := α)) x1 y1 x2 y2
    let dist23 := (Gen.projections.models.tinshift.squared (α := α)) x2 y2 x3 y3
    let dist13 := (Gen.projections.models.tinshift.squared (α := α)) x1 y1 x3 y3
    if ((dist12 < (Gen.projections.models.tinshift.EPS (α := α) : α)) ∨ (dist23 < (Gen.projections.models.tinshift.EPS (α := α) : α))) ∨ (dist13 < (Gen.projections.models.tinshift.EPS (α := α) : α)) then
      continue
    let mut t'2 : α := default
    match tin.fallback with
    | Gen.projections.models.tinshift.Fallback.NearestSide =>
      t'2 := Num.min (Num.min ((Gen.projections.models.tinshift.dist_segment (α := α)) x y x1 y1 x2 y2 dist12) ((Gen.projections.models.tinshift.dist_segment (α := α)) x y x2 y2 x3 y3 dist23)) ((Gen.projections.models.tinshift.dist_segment (α := α)) x y x1 y1 x3 y3 dist13)
    | Gen.projections.models.tinshift.Fallback.NearestCentroid =>
      let cx := ((x1 + x2) + x3) / (3.0 : α)
      let cy := ((y1 + y2) + y3) / (3.0 : α)
      t'2 := (Gen.projections.models.tinshift.squared (α := α)) x y cx cy
    | Gen.projections.models.tinshift.Fallback.None =>
      continue
    let d2 := t'2
    if d2 < best_d2 then
      best_d2 := d2
      best := some triangle
  let t'3 ← best
  let triangle := t'3
  let t'4 ← (Gen.projections.models.tinshift.barycentric (α := α)) tin triangle col_x col_y x y false
  let (l1, l2, l3) := t'4
  some (l1, l2, l3, triangle)

def Gen.projections.models.tinshift.Tin.apply {α : Type} [Num α] (self : (Gen.projections.models.tinshift.Tin α)) (x : α) (y : α) (z : α) (forward : Bool) : (Option (α × α × α)) := do
  let t'1 ← (Gen.projections.models.tinshift.find_triangle (α := α)) self x y forward
  let (l1, l2, l3, triangle) := t'1
  let t'2 := triangle
  let i1 := Rs.idx t'2 0
  let i2 := Rs.idx t'2 1
  let i3 := Rs.idx t'2 2
  let (x_out, y_out) := if self.horizontal = true then (let col_x := if forward = true then (2 : Int) else (0 : Int); let col_y := if forward = true then (3 : Int) else (1 : Int); ((((Gen.projections.models.tinshift.Tin.vertex (α := α) self i1 col_x) * l1) + ((Gen.projections.models.tinshift.Tin.vertex (α := α) self i2 col_x) * l2)) + ((Gen.projections.models.tinshift.Tin.vertex (α := α) self i3 col_x) * l3), (((Gen.projections.models.tinshift.Tin.vertex (α := α) self i1 col_y) * l1) + ((Gen.projections.models.tinshift.Tin.vertex (α := α) self i2 col_y) * l2)) + ((Gen.projections.models.tinshift.Tin.vertex (α := α) self i3 col_y) * l3))) else (x, y)
  let z_out := if self.vertical = true then (let column := if self.horizontal = true then (4 : Int) else (2 : Int); let delta := (((Gen.projections.models.tinshift.Tin.vertex (α := α) self i1 column) * l1) + ((Gen.projections.models.tinshift.Tin.vertex (α := α) self i2 column) * l2)) + ((Gen.projections.models.tinshift.Tin.vertex (α := α) self i3 column) * l3); if forward = true then (z + delta) else (z - delta)) else z
  some (x_out, y_out, z_out)

structure Gen.projections.models.tinshift.TinShift (α : Type) where
  tin : (Gen.projections.models.tinshift.Tin α)
  a : α
  es : α
deriving Inhabited

def Gen.projections.models.tinshift.TinShift.distance_ellipsoid {α : Type} [Num α] (self : (Gen.projections.models.tinshift.TinShift α)) : (α × α) :=
  (self.a, self.es)

def Gen.projections.models.tinshift.TinShift.forward {α : Type} [Num α] (self : (Gen.projections.models.tinshift.TinShift α)) (coord : (Gen.engine.Coord α)) : (Except Gen.engine.TransformError (Gen.engine.Coord α)) := do
  let t'1 ← Rs.okOr (Gen.projections.models.tinshift.Tin.apply (α := α) self.tin coord.x coord.y coord.z true) Gen.engine.TransformError.OutsideDomain
  let (x, y, z) := t'1
  return ({ x := x, y := y, z := z, t := coord.t } : (Gen.engine.Coord α))

def Gen.projections.models.tinshift.TinShift.input_kind {α : Type} [Num α] (self : (Gen.projections.models.tinshift.TinShift α)) : Gen.engine.IoKind :=
  Gen.engine.IoKind.Any

def Gen.projections.models.tinshift.TinShift.inverse {α : Type} [Num α] (self : (Gen.projections.models.tinshift.TinShift α)) (coord : (Gen.engine.Coord α)) : (Except Gen.engine.TransformError (Gen.engine.Coord α)) := do
  let t'1 ← Rs.okOr (Gen.projections.models.tinshift.Tin.apply (α := α) self.tin coord.x coord.y coord.z false) Gen.engine.TransformError.OutsideDomain
  let (x, y, z) := t'1
  return ({ x := x, y := y, z := z, t := coord.t } : (Gen.engine.Coord α))

def Gen.projections.models.tinshift.TinShift.output_kind {α : Type} [Num α] (self : (Gen.projections.models.tinshift.TinShift α)) : Gen.engine.IoKind :=
  Gen.engine.IoKind.Any

def Gen.projections.models.tinshift.TinShift.toStep {α : Type} [Num α] (self : (Gen.projections.models.tinshift.TinShift α)) : (Gen.engine.Step α) where
  forward := Gen.projections.models.tinshift.TinShift.forward (α := α) self
  inverse := Gen.projections.models.tinshift.TinShift.inverse (α := α) self
  input_kind := Gen.projections.models.tinshift.TinShift.input_kind (α := α) self
  output_kind := Gen.projections.models.tinshift.TinShift.output_kind (α := α) self

structure Gen.projections.models.tinshift.TinShiftFile (α : Type) where
  tin : (Gen.projections.models.tinshift.Tin α)
deriving Inhabited

structure Gen.projections.models.tinshift.TinShiftEvaluator (α : Type) where
  file : (Gen.projections.models.tinshift.TinShiftFile α)
deriving Inhabited

def Gen.projections.models.tinshift.TinShiftEvaluator.forward {α : Type} [Num α] (self : (Gen.projections.models.tinshift.TinShiftEvaluator α)) (x : α) (y : α) (z : α) : (Option (Array α)) :=
  Option.map (fun ((x'1, y'2, z'3) : (α × α × α)) => #[x'1, y'2, z'3]) (Gen.projections.models.tinshift.Tin.apply (α := α) self.file.tin x y z true)

def Gen.projections.models.tinshift.TinShiftEvaluator.inverse {α : Type} [Num α] (self : (Gen.projections.models.tinshift.TinShiftEvaluator α)) (x : α) (y : α) (z : α) : (Option (Array α)) :=
  Option.map (fun ((x'1, y'2, z'3) : (α × α × α)) => #[x'1, y'2, z'3]) (Gen.projections.models.tinshift.Tin.apply (α := α) self.file.tin x y z false)

def Gen.projections.models.tinshift.TinShiftEvaluator.new {α : Type} [Num α] (file : (Gen.projections.models.tinshift.TinShiftFile α)) : (Gen.projections.models.tinshift.TinShiftEvaluator α) :=
  ({ file := file } : (Gen.projections.models.tinshift.TinShiftEvaluator α))

def Gen.projections.models.tinshift.TinShiftFile.fallback_strategy {α : Type} [Num α] (self : (Gen.projections.models.tinshift.TinShiftFile α)) : Gen.projections.models.tinshift.FallbackStrategy :=
  match self.tin.fallback with | Gen.projections.models.tinshift.Fallback.None => Gen.projections.models.tinshift.FallbackStrategy.None | Gen.projections.models.tinshift.Fallback.NearestSide => Gen.projections.models.tinshift.FallbackStrategy.NearestSide | Gen.projections.models.tinshift.Fallback.NearestCentroid => Gen.projections.models.tinshift.FallbackStrategy.NearestCentroid

def Gen.projections.models.tinshift.TinShiftFile.file_type {α : Type} [Num α] (self : (Gen.projections.models.tinshift.TinShiftFile α)) : String :=
  self.tin.header.file_type

def Gen.projections.models.tinshift.TinShiftFile.format_version {α : Type} [Num α] (self : (Gen.projections.models.tinshift.TinShiftFile α)) : String :=
  self.tin.header.format_version

def Gen.projections.models.tinshift.TinShiftFile.input_crs {α : Type} [Num α] (self : (Gen.projections.models.tinshift.TinShiftFile α)) : String :=
  self.tin.header.input_crs

def Gen.projections.models.tinshift.TinShiftFile.output_crs {α : Type} [Num α] (self : (Gen.projections.models.tinshift.TinShiftFile α)) : String :=
  self.tin.header.output_crs

structure Gen.projections.models.tinshift.TinShiftFileError where
deriving Inhabited, Repr, DecidableEq

def Gen.projections.models.tinshift.has_suffix {α : Type} [Num α] (name : String) (suffix : String) : Bool :=
  Rs.endsWith (Rs.lower ((Rs.getO (Rs.split name (Rs.pAny #['/', '\\'])).reverse 0).getD name)) (Rs.pStr suffix)

def Gen.projections.models.tinshift.index_of {α : Type} [Num α] (value : (Gen.projections.models.json.Value α)) : (Option Int) := do
  let t'1 ← Gen.projections.models.json.Value.as_f64 (α := α) value
  let number := t'1
  if (¬ ((decide ((0.0 : α) ≤ number) && decide (number < (16777216.0 : α))) = true)) ∨ (¬ Num.eq (number - Num.trunc number) (0.0 : α)) then
    return (← none)
  some (Rs.satInt 0 (2 ^ 64 - 1) number)

def Gen.projections.models.tinshift.lookup_fid {α : Type} [Num α] (map : (Array (Int × Int))) (fid : Int) : (Except Gen.engine.CreateError Int) :=
  Rs.okOr (Option.map (fun ((_, index) : (Int × Int)) => index) (map.find? (fun ((key, _) : (Int × Int)) => decide (key = fid)))) (Gen.engine.CreateError.IllegalValue "file")

def Gen.projections.models.tinshift.vertex_sql {α : Type} [Num α] (horizontal : Bool) (vertical : Bool) (source_z : Bool) (offset_z : Bool) : String := Id.run do
  let mut sql := "SELECT fid, geom"
  if horizontal = true then
    sql := (sql ++ ", target_x, target_y")
  if vertical = true then
    if offset_z = true then
      sql := (sql ++ ", offset_z")
    else
      if source_z = true then
        sql := (sql ++ ", source_z, target_z")
  sql := sql ++ " FROM vertices ORDER BY fid"
  return sql

end ProjModel
