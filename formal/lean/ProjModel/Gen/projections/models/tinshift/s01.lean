-- Written by formal/extract from src/projections/models/tinshift.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.engine.s00
import ProjModel.Gen.outside.s00
import ProjModel.Gen.projections.models.json
import ProjModel.Gen.projections.models.tinshift.s00

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.projections.models.tinshift.TinShift.forward {α : Type} [Num α] (self : (Gen.projections.models.tinshift.TinShift α)) (coord : (Gen.engine.Coord α)) : (Except Gen.engine.TransformError (Gen.engine.Coord α)) := do
  let t'1 ← Rs.okOr (Gen.projections.models.tinshift.Tin.apply (α := α) self.tin coord.x coord.y coord.z true) Gen.engine.TransformError.OutsideDomain
  let (x, y, z) := t'1
  return ({ x := x, y := y, z := z, t := coord.t } : (Gen.engine.Coord α))

@[nospecialize] def Gen.projections.models.tinshift.TinShift.input_kind {α : Type} [Num α] (self : (Gen.projections.models.tinshift.TinShift α)) : Gen.engine.IoKind :=
  Gen.engine.IoKind.Any

@[nospecialize] def Gen.projections.models.tinshift.TinShift.inverse {α : Type} [Num α] (self : (Gen.projections.models.tinshift.TinShift α)) (coord : (Gen.engine.Coord α)) : (Except Gen.engine.TransformError (Gen.engine.Coord α)) := do
  let t'1 ← Rs.okOr (Gen.projections.models.tinshift.Tin.apply (α := α) self.tin coord.x coord.y coord.z false) Gen.engine.TransformError.OutsideDomain
  let (x, y, z) := t'1
  return ({ x := x, y := y, z := z, t := coord.t } : (Gen.engine.Coord α))

@[nospecialize] def Gen.projections.models.tinshift.TinShift.output_kind {α : Type} [Num α] (self : (Gen.projections.models.tinshift.TinShift α)) : Gen.engine.IoKind :=
  Gen.engine.IoKind.Any

@[nospecialize] def Gen.projections.models.tinshift.lookup_fid {α : Type} [Num α] (map : (Array (Int × Int))) (fid : Int) : (Except Gen.engine.CreateError Int) :=
  Rs.okOr (Option.map (fun ((_, index) : (Int × Int)) => index) (map.find? (fun ((key, _) : (Int × Int)) => decide (key = fid)))) (Gen.engine.CreateError.IllegalValue "file")

@[nospecialize] def Gen.projections.models.tinshift.vertex_row {α : Type} [Num α] (row : (Gen.outside.Row α)) (extra_count : Int) : (Except Gen.outside.SqlError (Int × (Array Int) × (Array α))) := do
  let t'1 ← Gen.outside.Row.get_int (α := α) row (0 : Int)
  let fid := t'1
  let t'2 ← Gen.outside.Row.get_bytes (α := α) row (1 : Int)
  let geom := t'2
  let mut extras : (Array α) := #[]
  for column in Rs.rangeI (0 : Int) extra_count do
    let t'3 ← Gen.outside.Row.get_real (α := α) row ((2 : Int) + column)
    extras := extras.push t'3
  return (fid, geom, extras)

@[nospecialize] def Gen.projections.models.tinshift.load_gpkg {α : Type} [Num α] (bytes : (Array Int)) : (Except Gen.engine.CreateError (Gen.projections.models.tinshift.Tin α)) := do
  let t'1 ← Except.mapError (fun (_ : Gen.outside.SqlError) => Gen.engine.CreateError.IllegalValue "file") ((Gen.outside.Connection.of_bytes (α := α)) bytes)
  let connection := t'1
  let t'2 ← Except.mapError (fun (_ : Gen.outside.SqlError) => Gen.engine.CreateError.IllegalValue "file") (Gen.outside.Connection.query_row (α := α) connection "SELECT metadata FROM gpkg_metadata WHERE md_standard_uri = 'https://proj.org'" #[] (fun (row : (Gen.outside.Row α)) => Gen.outside.Row.get_text (α := α) row (0 : Int)) : (Except Gen.outside.SqlError String))
  let metadata := t'2
  let t'3 ← Rs.okOr (((Gen.projections.models.json.parse (α := α)) metadata).bind (fun (value : (Gen.projections.models.json.Value α)) => Gen.projections.models.json.Value.as_object (α := α) value)) (Gen.engine.CreateError.IllegalValue "file")
  let root := t'3
  if ((Gen.projections.models.json.req_str (α := α)) root "file_type") ≠ (some "triangulation_file") then
    throw (Gen.engine.CreateError.IllegalValue "file")
  let version := ((Gen.projections.models.json.req_str (α := α)) root "format_version").getD ""
  if ¬ ((Rs.startsWith version (Rs.pStr "1.")) = true) then
    throw (Gen.engine.CreateError.IllegalValue "file")
  let mut horizontal := false
  let mut vertical := false
  let t'4 ← Rs.okOr ((Gen.projections.models.json.arr (α := α)) root "transformed_components") (Gen.engine.CreateError.IllegalValue "file")
  let components := t'4
  for item in components do
    match Gen.projections.models.json.Value.as_str (α := α) item with
    | some "horizontal" =>
      horizontal := true
    | some "vertical" =>
      vertical := true
    | _ =>
      throw (Gen.engine.CreateError.IllegalValue "file")
  let mut fallback := Gen.projections.models.tinshift.Fallback.None
  if (Rs.mapHas root "fallback_strategy") = true then
    let mut t'8 : Gen.projections.models.tinshift.Fallback := default
    match (Gen.projections.models.json.req_str (α := α)) root "fallback_strategy" with
    | some "nearest_side" =>
      t'8 := Gen.projections.models.tinshift.Fallback.NearestSide
    | some "nearest_centroid" =>
      t'8 := Gen.projections.models.tinshift.Fallback.NearestCentroid
    | some "none" =>
      t'8 := Gen.projections.models.tinshift.Fallback.None
    | _ =>
      throw (Gen.engine.CreateError.IllegalValue "file")
    fallback := t'8
  let mut names : (Array String) := #[]
  if True then
    let t'9 ← Except.mapError (fun (_ : Gen.outside.SqlError) => Gen.engine.CreateError.IllegalValue "file") (Gen.outside.Connection.prepare (α := α) connection "PRAGMA table_info(vertices)")
    let mut info := t'9
    let t'10 ← Except.mapError (fun (_ : Gen.outside.SqlError) => Gen.engine.CreateError.IllegalValue "file") (Gen.outside.Statement.query_map (α := α) info #[] (fun (row : (Gen.outside.Row α)) => Gen.outside.Row.get_text (α := α) row (1 : Int)) : (Except Gen.outside.SqlError (Array (Except Gen.outside.SqlError String))))
    let rows := t'10
    for name in rows do
      let t'11 ← Except.mapError (fun (_ : Gen.outside.SqlError) => Gen.engine.CreateError.IllegalValue "file") name
      let name'12 := t'11
      if (name'12 ≠ "fid") ∧ (name'12 ≠ "geom") then
        names := names.push name'12
  let has := fun (needle : String) => names.any (fun (name : String) => decide (name = needle))
  if (horizontal = true) ∧ ((¬ ((has "target_x") = true)) ∨ (¬ ((has "target_y") = true))) then
    throw (Gen.engine.CreateError.IllegalValue "file")
  if (vertical = true) ∧ (¬ ((((has "source_z") = true) ∧ ((has "target_z") = true)) ∨ ((has "offset_z") = true))) then
    throw (Gen.engine.CreateError.IllegalValue "file")
  let offset_z := has "offset_z"
  let source_z := has "source_z"
  let select := (Gen.projections.models.tinshift.vertex_sql (α := α)) horizontal vertical source_z offset_z
  let extra_count := (if horizontal = true then (2 : Int) else (0 : Int)) + (if vertical = true then (if offset_z = true then (1 : Int) else (2 : Int)) else (0 : Int))
  let stored := ((2 : Int) + (if horizontal = true then (2 : Int) else (0 : Int))) + (if vertical = true then (1 : Int) else (0 : Int))
  let t'13 ← Except.mapError (fun (_ : Gen.outside.SqlError) => Gen.engine.CreateError.IllegalValue "file") (Gen.outside.Connection.prepare (α := α) connection select)
  let mut statement := t'13
  let mut fid_to_index := #[]
  let mut vertices : (Array α) := #[]
  let t'14 ← Except.mapError (fun (_ : Gen.outside.SqlError) => Gen.engine.CreateError.IllegalValue "file") (Gen.outside.Statement.query_map (α := α) statement #[] (fun (row : (Gen.outside.Row α)) => (Gen.projections.models.tinshift.vertex_row (α := α)) row extra_count) : (Except Gen.outside.SqlError (Array (Except Gen.outside.SqlError (Int × (Array Int) × (Array α))))))
  let rows := t'14
  for row in rows do
    let t'15 ← Except.mapError (fun (_ : Gen.outside.SqlError) => Gen.engine.CreateError.IllegalValue "file") row
    let (fid, geom, extras) := t'15
    let t'16 ← Rs.okOr ((Gen.projections.models.tinshift.gpkg_xy (α := α)) geom) (Gen.engine.CreateError.IllegalValue "file")
    let (x, y) := t'16
    let index := Int.tdiv (Int.ofNat vertices.size) stored
    fid_to_index := fid_to_index.push (fid, index)
    vertices := vertices.push x
    vertices := vertices.push y
    if horizontal = true then
      let t'17 ← Rs.okOr (Rs.getO extras 0) (Gen.engine.CreateError.IllegalValue "file")
      vertices := vertices.push t'17
      let t'18 ← Rs.okOr (Rs.getO extras (1 : Int)) (Gen.engine.CreateError.IllegalValue "file")
      vertices := vertices.push t'18
    if vertical = true then
      if (has "offset_z") = true then
        let t'19 ← Rs.okOr (extras.back?) (Gen.engine.CreateError.IllegalValue "file")
        let offset := t'19
        vertices := vertices.push offset
      else
        let base := if horizontal = true then (2 : Int) else (0 : Int)
        let t'20 ← Rs.okOr (Rs.getO extras base) (Gen.engine.CreateError.IllegalValue "file")
        let source := t'20
        let t'21 ← Rs.okOr (Rs.getO extras (base + (1 : Int))) (Gen.engine.CreateError.IllegalValue "file")
        let target := t'21
        vertices := vertices.push (target - source)
  let mut triangles : (Array (Array Int)) := #[]
  let t'22 ← Except.mapError (fun (_ : Gen.outside.SqlError) => Gen.engine.CreateError.IllegalValue "file") (Gen.outside.Connection.prepare (α := α) connection "SELECT idx_vertex1, idx_vertex2, idx_vertex3 FROM triangles_def")
  let mut tri := t'22
  let t'29 ← (Except.mapError (fun (_ : Gen.outside.SqlError) => Gen.engine.CreateError.IllegalValue "file") (Gen.outside.Statement.query_map (α := α) tri #[] (fun (row : (Gen.outside.Row α)) => (do
          let t'26 ← Gen.outside.Row.get_int (α := α) row (0 : Int)
          let t'27 ← Gen.outside.Row.get_int (α := α) row (1 : Int)
          let t'28 ← Gen.outside.Row.get_int (α := α) row (2 : Int)
          return (t'26, t'27, t'28))) : (Except Gen.outside.SqlError (Array (Except Gen.outside.SqlError (Int × Int × Int))))))
  let mapped := t'29
  for item in mapped do
    let t'30 ← Except.mapError (fun (_ : Gen.outside.SqlError) => Gen.engine.CreateError.IllegalValue "file") item
    let (a, b, c) := t'30
    let t'31 ← (Gen.projections.models.tinshift.lookup_fid (α := α)) fid_to_index a
    let t'32 ← (Gen.projections.models.tinshift.lookup_fid (α := α)) fid_to_index b
    let t'33 ← (Gen.projections.models.tinshift.lookup_fid (α := α)) fid_to_index c
    triangles := triangles.push #[t'31, t'32, t'33]
  if (vertices.isEmpty = true) ∨ (triangles.isEmpty = true) then
    throw (Gen.engine.CreateError.IllegalValue "file")
  return ({ header := (default : Gen.projections.models.tinshift.Header), horizontal := horizontal, vertical := vertical, columns := stored, vertices := vertices, triangles := triangles, fallback := fallback } : (Gen.projections.models.tinshift.Tin α))

end ProjModel
