-- Written by formal/extract from src/projections/models/tinshift.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.projections.models.json

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

inductive Gen.projections.models.tinshift.Fallback where
  | None
  | NearestSide
  | NearestCentroid
deriving Inhabited, Repr, DecidableEq
def Gen.projections.models.tinshift.Fallback.toIdx : Gen.projections.models.tinshift.Fallback → Int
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

structure Gen.projections.models.tinshift.TinShift (α : Type) where
  tin : (Gen.projections.models.tinshift.Tin α)
  a : α
  es : α
deriving Inhabited

@[nospecialize] def Gen.projections.models.tinshift.TinShift.distance_ellipsoid {α : Type} [Num α] (self : (Gen.projections.models.tinshift.TinShift α)) : (α × α) :=
  (self.a, self.es)

@[nospecialize] def Gen.projections.models.tinshift.Tin.vertex {α : Type} [Num α] (self : (Gen.projections.models.tinshift.Tin α)) (index : Int) (column : Int) : α :=
  Rs.idx self.vertices ((index * self.columns) + column)

@[nospecialize] def Gen.projections.models.tinshift.EPS {α : Type} [Num α] : α :=
  (1.0e-10 : α)

@[nospecialize] def Gen.projections.models.tinshift.barycentric {α : Type} [Num α] (tin : (Gen.projections.models.tinshift.Tin α)) (triangle : (Array Int)) (col_x : Int) (col_y : Int) (x : α) (y : α) (inside : Bool) : (Option (α × α × α)) := Id.run do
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
  if (inside = true) ∧ (¬ (((((l1 ≥ (-(Gen.projections.models.tinshift.EPS (α := α) : α))) ∧ (l1 ≤ ((1.0 : α) + (Gen.projections.models.tinshift.EPS (α := α) : α)))) ∧ (l2 ≥ (-(Gen.projections.models.tinshift.EPS (α := α) : α)))) ∧ (l2 ≤ ((1.0 : α) + (Gen.projections.models.tinshift.EPS (α := α) : α)))) ∧ (l3 ≥ (-(Gen.projections.models.tinshift.EPS (α := α) : α))))) then
    return none
  return some (l1, l2, l3)

@[nospecialize] def Gen.projections.models.tinshift.squared {α : Type} [Num α] (x1 : α) (y1 : α) (x2 : α) (y2 : α) : α :=
  (let dx := x1 - x2; let dy := y1 - y2; (dx * dx) + (dy * dy))

@[nospecialize] def Gen.projections.models.tinshift.dist_segment {α : Type} [Num α] (x : α) (y : α) (x1 : α) (y1 : α) (x2 : α) (y2 : α) (dist12 : α) : α :=
  (let t := (((x - x1) * (x2 - x1)) + ((y - y1) * (y2 - y1))) / dist12; if t ≤ (0.0 : α) then ((Gen.projections.models.tinshift.squared (α := α)) x y x1 y1) else (if t ≥ (1.0 : α) then ((Gen.projections.models.tinshift.squared (α := α)) x y x2 y2) else ((Gen.projections.models.tinshift.squared (α := α)) x y (x1 + (t * (x2 - x1))) (y1 + (t * (y2 - y1))))))

@[nospecialize] def Gen.projections.models.tinshift.find_triangle {α : Type} [Num α] (tin : (Gen.projections.models.tinshift.Tin α)) (x : α) (y : α) (forward : Bool) : (Option (α × α × α × (Array Int))) := do
  let col_x := if (tin.horizontal = true) ∧ (¬ (forward = true)) then (2 : Int) else (0 : Int)
  let col_y := if (tin.horizontal = true) ∧ (¬ (forward = true)) then (3 : Int) else (1 : Int)
  for triangle in tin.triangles do
    match (Gen.projections.models.tinshift.barycentric (α := α)) tin triangle col_x col_y x y true with
    | some (l1, l2, l3) =>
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
  let t'6 ← best
  let triangle := t'6
  let t'7 ← (Gen.projections.models.tinshift.barycentric (α := α)) tin triangle col_x col_y x y false
  let (l1, l2, l3) := t'7
  some (l1, l2, l3, triangle)

@[nospecialize] def Gen.projections.models.tinshift.Tin.apply {α : Type} [Num α] (self : (Gen.projections.models.tinshift.Tin α)) (x : α) (y : α) (z : α) (forward : Bool) : (Option (α × α × α)) := do
  let t'1 ← (Gen.projections.models.tinshift.find_triangle (α := α)) self x y forward
  let (l1, l2, l3, triangle) := t'1
  let t'2 := triangle
  let i1 := Rs.idx t'2 0
  let i2 := Rs.idx t'2 1
  let i3 := Rs.idx t'2 2
  let (x_out, y_out) := if self.horizontal = true then (let col_x := if forward = true then (2 : Int) else (0 : Int); let col_y := if forward = true then (3 : Int) else (1 : Int); ((((Gen.projections.models.tinshift.Tin.vertex (α := α) self i1 col_x) * l1) + ((Gen.projections.models.tinshift.Tin.vertex (α := α) self i2 col_x) * l2)) + ((Gen.projections.models.tinshift.Tin.vertex (α := α) self i3 col_x) * l3), (((Gen.projections.models.tinshift.Tin.vertex (α := α) self i1 col_y) * l1) + ((Gen.projections.models.tinshift.Tin.vertex (α := α) self i2 col_y) * l2)) + ((Gen.projections.models.tinshift.Tin.vertex (α := α) self i3 col_y) * l3))) else (x, y)
  let z_out := if self.vertical = true then (let column := if self.horizontal = true then (4 : Int) else (2 : Int); let delta := (((Gen.projections.models.tinshift.Tin.vertex (α := α) self i1 column) * l1) + ((Gen.projections.models.tinshift.Tin.vertex (α := α) self i2 column) * l2)) + ((Gen.projections.models.tinshift.Tin.vertex (α := α) self i3 column) * l3); if forward = true then (z + delta) else (z - delta)) else z
  some (x_out, y_out, z_out)

@[nospecialize] def Gen.projections.models.tinshift.has_suffix {α : Type} [Num α] (name : String) (suffix : String) : Bool :=
  Rs.endsWith (Rs.lower ((Rs.getO (Rs.split name (Rs.pAny #['/', '\\'])).reverse 0).getD name)) (Rs.pStr suffix)

@[nospecialize] def Gen.projections.models.tinshift.f64_bytes {α : Type} [Num α] (bytes : (Array Int)) (little : Bool) : (Option α) := Id.run do
  let mut raw := Array.replicate (Int.toNat (8 : Int)) (0 : Int)
  raw := bytes
  if ¬ (little = true) then
    raw := raw.reverse
  return some (Num.ofBits (Rs.leInt raw) : α)

@[nospecialize] def Gen.projections.models.tinshift.gpkg_xy {α : Type} [Num α] (blob : (Array Int)) : (Option (α × α)) := do
  if (((Int.ofNat blob.size) < (8 : Int)) ∨ ((Rs.idx blob (0 : Int)) ≠ (71 : Int))) ∨ ((Rs.idx blob (1 : Int)) ≠ (80 : Int)) then
    return (← none)
  let envelope := Rs.bitAnd (Rs.shr (Rs.idx blob (3 : Int)) (1 : Int)) (7 : Int)
  let mut t'1 : Int := default
  match envelope with
  | 0 =>
    t'1 := (0 : Int)
  | 1 =>
    t'1 := (32 : Int)
  | 2 | 3 =>
    t'1 := (48 : Int)
  | 4 =>
    t'1 := (64 : Int)
  | _ =>
    return (← none)
  let extra := t'1
  let wkb := (8 : Int) + extra
  let t'7 ← Rs.getO blob wkb
  let order := t'7
  let little := decide (order = (1 : Int))
  let t'8 ← if (wkb + (5 : Int)) ≤ (wkb + (13 : Int)) ∧ (wkb + (13 : Int)) ≤ Int.ofNat blob.size then some (Rs.slice blob (wkb + (5 : Int)) (wkb + (13 : Int))) else none
  let t'9 ← (Gen.projections.models.tinshift.f64_bytes (α := α)) t'8 little
  let x := t'9
  let t'10 ← if (wkb + (13 : Int)) ≤ (wkb + (21 : Int)) ∧ (wkb + (21 : Int)) ≤ Int.ofNat blob.size then some (Rs.slice blob (wkb + (13 : Int)) (wkb + (21 : Int))) else none
  let t'11 ← (Gen.projections.models.tinshift.f64_bytes (α := α)) t'10 little
  let y := t'11
  some (x, y)

@[nospecialize] def Gen.projections.models.tinshift.vertex_sql {α : Type} [Num α] (horizontal : Bool) (vertical : Bool) (source_z : Bool) (offset_z : Bool) : String := Id.run do
  let mut sql := "SELECT fid, geom"
  if horizontal = true then
    sql := sql ++ ", target_x, target_y"
  if vertical = true then
    if offset_z = true then
      sql := sql ++ ", offset_z"
    else
      if source_z = true then
        sql := sql ++ ", source_z, target_z"
  sql := sql ++ " FROM vertices ORDER BY fid"
  return sql

@[nospecialize] def Gen.projections.models.tinshift.index_of {α : Type} [Num α] (value : (Gen.projections.models.json.Value α)) : (Option Int) := do
  let t'1 ← Gen.projections.models.json.Value.as_f64 (α := α) value
  let number := t'1
  if (¬ ((decide ((0.0 : α) ≤ number) && decide (number < (16777216.0 : α))) = true)) ∨ (¬ Num.eq (number - Num.trunc number) (0.0 : α)) then
    return (← none)
  some (Rs.satInt 0 (2 ^ 64 - 1) number)

@[nospecialize] def Gen.projections.models.tinshift.parse_json {α : Type} [Num α] (text : String) : (Option (Gen.projections.models.tinshift.Tin α)) := do
  let t'1 ← (Gen.projections.models.json.parse (α := α)) text
  let t'2 ← Gen.projections.models.json.Value.as_object (α := α) t'1
  let root := t'2
  let t'3 ← (Gen.projections.models.json.req_str (α := α)) root "file_type"
  if t'3 ≠ "triangulation_file" then
    return (← none)
  let t'4 ← (Gen.projections.models.json.req_str (α := α)) root "format_version"
  let version := t'4
  if ¬ ((Rs.startsWith version (Rs.pStr "1.")) = true) then
    return (← none)
  let mut fallback := Gen.projections.models.tinshift.Fallback.None
  if (Rs.mapHas root "fallback_strategy") = true then
    if version ≠ "1.1" then
      return (← none)
    let mut t'5 : Gen.projections.models.tinshift.Fallback := default
    let t'6 ← (Gen.projections.models.json.opt_str (α := α)) root "fallback_strategy"
    match t'6 with
    | "nearest_side" =>
      t'5 := Gen.projections.models.tinshift.Fallback.NearestSide
    | "nearest_centroid" =>
      t'5 := Gen.projections.models.tinshift.Fallback.NearestCentroid
    | "none" =>
      t'5 := Gen.projections.models.tinshift.Fallback.None
    | _ =>
      return (← none)
    fallback := t'5
  let mut horizontal := false
  let mut vertical := false
  let t'7 ← (Gen.projections.models.json.arr (α := α)) root "transformed_components"
  for item in t'7 do
    let t'8 ← Gen.projections.models.json.Value.as_str (α := α) item
    match t'8 with
    | "horizontal" =>
      horizontal := true
    | "vertical" =>
      vertical := true
    | _ =>
      return (← none)
  let t'9 ← (Gen.projections.models.json.arr (α := α)) root "vertices_columns"
  let columns := t'9
  let mut source_x : (Option Int) := none
  let mut source_y : (Option Int) := none
  let mut source_z : (Option Int) := none
  let mut target_x : (Option Int) := none
  let mut target_y : (Option Int) := none
  let mut target_z : (Option Int) := none
  let mut offset_z : (Option Int) := none
  for (index, column) in columns.mapIdx fun k x => ((k : Int), x) do
    let t'10 ← Gen.projections.models.json.Value.as_str (α := α) column
    match t'10 with
    | "source_x" =>
      source_x := some index
    | "source_y" =>
      source_y := some index
    | "source_z" =>
      source_z := some index
    | "target_x" =>
      target_x := some index
    | "target_y" =>
      target_y := some index
    | "target_z" =>
      target_z := some index
    | "offset_z" =>
      offset_z := some index
    | _ =>
      pure ()
  let t'11 ← source_x
  let source_x'12 := t'11
  let t'13 ← source_y
  let source_y'14 := t'13
  if (horizontal = true) ∧ ((target_x.isNone = true) ∨ (target_y.isNone = true)) then
    return (← none)
  if ((vertical = true) ∧ (offset_z.isNone = true)) ∧ ((source_z.isNone = true) ∨ (target_z.isNone = true)) then
    return (← none)
  let t'15 ← (Gen.projections.models.json.arr (α := α)) root "triangles_columns"
  let tri_cols := t'15
  let mut i1 : (Option Int) := none
  let mut i2 : (Option Int) := none
  let mut i3 : (Option Int) := none
  for (index, column) in tri_cols.mapIdx fun k x => ((k : Int), x) do
    let t'16 ← Gen.projections.models.json.Value.as_str (α := α) column
    match t'16 with
    | "idx_vertex1" =>
      i1 := some index
    | "idx_vertex2" =>
      i2 := some index
    | "idx_vertex3" =>
      i3 := some index
    | _ =>
      pure ()
  let t'17 ← i1
  let t'18 ← i2
  let t'19 ← i3
  let (i1'20, i2'21, i3'22) := (t'17, t'18, t'19)
  let mut stored := (2 : Int)
  if horizontal = true then
    stored := stored + (2 : Int)
  if vertical = true then
    stored := stored + (1 : Int)
  let mut vertices : (Array α) := #[]
  let t'23 ← (Gen.projections.models.json.arr (α := α)) root "vertices"
  let raw := t'23
  for vertex in raw do
    let t'24 ← Gen.projections.models.json.Value.as_array (α := α) vertex
    let row := t'24
    if (Int.ofNat row.size) ≠ (Int.ofNat columns.size) then
      return (← none)
    let t'25 ← Rs.getO row source_x'12
    let t'26 ← Gen.projections.models.json.Value.as_f64 (α := α) t'25
    vertices := vertices.push t'26
    let t'27 ← Rs.getO row source_y'14
    let t'28 ← Gen.projections.models.json.Value.as_f64 (α := α) t'27
    vertices := vertices.push t'28
    if horizontal = true then
      let t'29 ← target_x
      let t'30 ← Rs.getO row t'29
      let t'31 ← Gen.projections.models.json.Value.as_f64 (α := α) t'30
      vertices := vertices.push t'31
      let t'32 ← target_y
      let t'33 ← Rs.getO row t'32
      let t'34 ← Gen.projections.models.json.Value.as_f64 (α := α) t'33
      vertices := vertices.push t'34
    if vertical = true then
      match offset_z with
      | some offset =>
        let t'36 ← Rs.getO row offset
        let t'37 ← Gen.projections.models.json.Value.as_f64 (α := α) t'36
        vertices := vertices.push t'37
      | _ =>
        let t'39 ← source_z
        let t'40 ← Rs.getO row t'39
        let t'41 ← Gen.projections.models.json.Value.as_f64 (α := α) t'40
        let source := t'41
        let t'42 ← target_z
        let t'43 ← Rs.getO row t'42
        let t'44 ← Gen.projections.models.json.Value.as_f64 (α := α) t'43
        let target := t'44
        vertices := vertices.push (target - source)
  let mut triangles : (Array (Array Int)) := #[]
  let t'45 ← (Gen.projections.models.json.arr (α := α)) root "triangles"
  for triangle in t'45 do
    let t'46 ← Gen.projections.models.json.Value.as_array (α := α) triangle
    let row := t'46
    if (Int.ofNat row.size) ≠ (Int.ofNat tri_cols.size) then
      return (← none)
    let t'47 ← Rs.getO row i1'20
    let t'48 ← (Gen.projections.models.tinshift.index_of (α := α)) t'47
    let a := t'48
    let t'49 ← Rs.getO row i2'21
    let t'50 ← (Gen.projections.models.tinshift.index_of (α := α)) t'49
    let b := t'50
    let t'51 ← Rs.getO row i3'22
    let t'52 ← (Gen.projections.models.tinshift.index_of (α := α)) t'51
    let c := t'52
    if ((a ≥ (Int.ofNat raw.size)) ∨ (b ≥ (Int.ofNat raw.size))) ∨ (c ≥ (Int.ofNat raw.size)) then
      return (← none)
    triangles := triangles.push #[a, b, c]
  let text_of : (String → String) := fun (key : String) => ((Rs.mapGet root key).bind (Gen.projections.models.json.Value.as_str (α := α))).getD default
  let header := ({ file_type := text_of "file_type", format_version := version, input_crs := text_of "input_crs", output_crs := text_of "output_crs" } : Gen.projections.models.tinshift.Header)
  some ({ header := header, horizontal := horizontal, vertical := vertical, columns := stored, vertices := vertices, triangles := triangles, fallback := fallback } : (Gen.projections.models.tinshift.Tin α))

@[nospecialize] def Gen.projections.models.tinshift.keys {α : Type} [Num α] : (Array String) :=
  #["file"]

inductive Gen.projections.models.tinshift.FallbackStrategy where
  | None
  | NearestSide
  | NearestCentroid
deriving Inhabited, Repr, DecidableEq
def Gen.projections.models.tinshift.FallbackStrategy.toIdx : Gen.projections.models.tinshift.FallbackStrategy → Int
  | .None => 0
  | .NearestSide => 1
  | .NearestCentroid => 2

structure Gen.projections.models.tinshift.TinShiftFile (α : Type) where
  tin : (Gen.projections.models.tinshift.Tin α)
deriving Inhabited

structure Gen.projections.models.tinshift.TinShiftEvaluator (α : Type) where
  file : (Gen.projections.models.tinshift.TinShiftFile α)
deriving Inhabited

@[nospecialize] def Gen.projections.models.tinshift.TinShiftEvaluator.forward {α : Type} [Num α] (self : (Gen.projections.models.tinshift.TinShiftEvaluator α)) (x : α) (y : α) (z : α) : (Option (Array α)) :=
  Option.map (fun ((x'1, y'2, z'3) : (α × α × α)) => #[x'1, y'2, z'3]) (Gen.projections.models.tinshift.Tin.apply (α := α) self.file.tin x y z true)

@[nospecialize] def Gen.projections.models.tinshift.TinShiftEvaluator.inverse {α : Type} [Num α] (self : (Gen.projections.models.tinshift.TinShiftEvaluator α)) (x : α) (y : α) (z : α) : (Option (Array α)) :=
  Option.map (fun ((x'1, y'2, z'3) : (α × α × α)) => #[x'1, y'2, z'3]) (Gen.projections.models.tinshift.Tin.apply (α := α) self.file.tin x y z false)

@[nospecialize] def Gen.projections.models.tinshift.TinShiftEvaluator.new {α : Type} [Num α] (file : (Gen.projections.models.tinshift.TinShiftFile α)) : (Gen.projections.models.tinshift.TinShiftEvaluator α) :=
  ({ file := file } : (Gen.projections.models.tinshift.TinShiftEvaluator α))

@[nospecialize] def Gen.projections.models.tinshift.TinShiftFile.fallback_strategy {α : Type} [Num α] (self : (Gen.projections.models.tinshift.TinShiftFile α)) : Gen.projections.models.tinshift.FallbackStrategy :=
  match self.tin.fallback with | Gen.projections.models.tinshift.Fallback.None => Gen.projections.models.tinshift.FallbackStrategy.None | Gen.projections.models.tinshift.Fallback.NearestSide => Gen.projections.models.tinshift.FallbackStrategy.NearestSide | Gen.projections.models.tinshift.Fallback.NearestCentroid => Gen.projections.models.tinshift.FallbackStrategy.NearestCentroid

@[nospecialize] def Gen.projections.models.tinshift.TinShiftFile.file_type {α : Type} [Num α] (self : (Gen.projections.models.tinshift.TinShiftFile α)) : String :=
  self.tin.header.file_type

@[nospecialize] def Gen.projections.models.tinshift.TinShiftFile.fmt {α : Type} [Num α] (self : (Gen.projections.models.tinshift.TinShiftFile α)) (f : String) : (Except Unit String) := do
  let mut f := f
  let t'1 := f
  f := f ++ ("TinShiftFile { file_type: " ++ (Rs.quoted self.tin.header.file_type) ++ ", format_version: " ++ (Rs.quoted self.tin.header.format_version) ++ ", .. }")
  .ok ()
  return f

@[nospecialize] def Gen.projections.models.tinshift.TinShiftFile.format_version {α : Type} [Num α] (self : (Gen.projections.models.tinshift.TinShiftFile α)) : String :=
  self.tin.header.format_version

@[nospecialize] def Gen.projections.models.tinshift.TinShiftFile.input_crs {α : Type} [Num α] (self : (Gen.projections.models.tinshift.TinShiftFile α)) : String :=
  self.tin.header.input_crs

@[nospecialize] def Gen.projections.models.tinshift.TinShiftFile.output_crs {α : Type} [Num α] (self : (Gen.projections.models.tinshift.TinShiftFile α)) : String :=
  self.tin.header.output_crs

structure Gen.projections.models.tinshift.TinShiftFileError where
deriving Inhabited, Repr, DecidableEq

@[nospecialize] def Gen.projections.models.tinshift.TinShiftFile.parse {α : Type} [Num α] (text : String) : (Except Gen.projections.models.tinshift.TinShiftFileError (Gen.projections.models.tinshift.TinShiftFile α)) :=
  Rs.okOr (Option.map (fun (tin : (Gen.projections.models.tinshift.Tin α)) => ({ tin := tin } : (Gen.projections.models.tinshift.TinShiftFile α))) ((Gen.projections.models.tinshift.parse_json (α := α)) text)) Gen.projections.models.tinshift.TinShiftFileError.mk

@[nospecialize] def Gen.projections.models.tinshift.TinShiftFileError.fmt {α : Type} [Num α] (self : Gen.projections.models.tinshift.TinShiftFileError) (f : String) : (Except Unit String) := do
  let mut f := f
  let t'1 := f
  f := f ++ "invalid triangulation file"
  .ok ()
  return f

end ProjModel
