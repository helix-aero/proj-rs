-- Written by formal/extract from formal/extract/model/outside.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.geo_impl.s19
import ProjModel.Gen.outside.s00
import ProjModel.Gen.proj.s01
import ProjModel.Gen.proj.s05

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.outside.GeoCoord.transform {α : Type} [Num α] (self : (Gen.outside.GeoCoord α)) (proj : (Gen.proj.Proj α)) : (Except Gen.proj.ProjError (Gen.outside.GeoCoord α)) := do
  let mut self := self
  let t'1 ← (Gen.geo_impl.convert (α := α)) proj self
  self := t'1
  return self

@[nospecialize] def Gen.outside.GeoCoord.transformed {α : Type} [Num α] (self : (Gen.outside.GeoCoord α)) (proj : (Gen.proj.Proj α)) : (Except Gen.proj.ProjError (Gen.outside.GeoCoord α)) := do
  let mut output := self
  let t'2 ← Gen.outside.GeoCoord.transform (α := α) output proj
  output := t'2
  return output

@[nospecialize] def Gen.outside.GeoLine.transform {α : Type} [Num α] (self : (Gen.outside.GeoLine α)) (proj : (Gen.proj.Proj α)) : (Except Gen.proj.ProjError (Gen.outside.GeoLine α)) := do
  let mut self := self
  let t'2 ← Gen.outside.GeoCoord.transform (α := α) self.start proj
  self := ({ self with start := t'2 } : (Gen.outside.GeoLine α))
  let t'4 ← Gen.outside.GeoCoord.transform (α := α) self.end' proj
  self := ({ self with end' := t'4 } : (Gen.outside.GeoLine α))
  return self

@[nospecialize] def Gen.outside.GeoLineString.transform {α : Type} [Num α] (self : (Gen.outside.GeoLineString α)) (proj : (Gen.proj.Proj α)) : (Except Gen.proj.ProjError (Gen.outside.GeoLineString α)) := do
  let mut self := self
  let t'2 ← Gen.geo_impl.convert_array (α := α) proj self.f0
  self := ({ self with f0 := t'2 } : (Gen.outside.GeoLineString α))
  return self

@[nospecialize] def Gen.outside.GeoMultiLineString.transform {α : Type} [Num α] (self : (Gen.outside.GeoMultiLineString α)) (proj : (Gen.proj.Proj α)) : (Except Gen.proj.ProjError (Gen.outside.GeoMultiLineString α)) := do
  let mut self := self
  for t'2 in Rs.rangeI 0 (Int.ofNat self.f0.size) do
    let t'5 := t'2
    let t'7 ← Gen.outside.GeoLineString.transform (α := α) (Rs.idx self.f0 t'5) proj
    self := ({ self with f0 := Rs.setIdx self.f0 t'5 t'7 } : (Gen.outside.GeoMultiLineString α))
  return self

@[nospecialize] def Gen.outside.GeoMultiPoint.transform {α : Type} [Num α] (self : (Gen.outside.GeoMultiPoint α)) (proj : (Gen.proj.Proj α)) : (Except Gen.proj.ProjError (Gen.outside.GeoMultiPoint α)) := do
  let mut self := self
  let mut points := self.f0.map (fun (p : (Gen.outside.GeoPoint α)) => p.f0)
  let t'3 := Gen.geo_impl.convert_array (α := α) proj points
  match t'3 with
  | .ok t'2 =>
    points := t'2
  | .error _ => pure ()
  let result := Except.map (fun _ => ()) t'3
  self := ({ self with f0 := points.map (fun (p : (Gen.outside.GeoCoord α)) => Gen.outside.GeoPoint.mk p) } : (Gen.outside.GeoMultiPoint α))
  let t'4 ← result
  return self

@[nospecialize] def Gen.outside.GeoPolygon.transform {α : Type} [Num α] (self : (Gen.outside.GeoPolygon α)) (proj : (Gen.proj.Proj α)) : (Except Gen.proj.ProjError (Gen.outside.GeoPolygon α)) := do
  let mut self := self
  let t'3 := Gen.outside.GeoLineString.transform (α := α) self.exterior proj
  match t'3 with
  | .ok t'2 =>
    self := ({ self with exterior := t'2 } : (Gen.outside.GeoPolygon α))
  | .error _ => pure ()
  let exterior_result := Except.map (fun _ => ()) t'3
  let t'5 := Gen.outside.GeoLineString.close (α := α) self.exterior
  self := ({ self with exterior := t'5 } : (Gen.outside.GeoPolygon α))
  let t'6 ← exterior_result
  let mut interiors_result := .ok ()
  for t'8 in Rs.rangeI 0 (Int.ofNat self.interiors.size) do
    let t'11 := t'8
    if interiors_result.toOption.isSome = true then
      let t'14 := Gen.outside.GeoLineString.transform (α := α) (Rs.idx self.interiors t'11) proj
      match t'14 with
      | .ok t'13 =>
        self := ({ self with interiors := Rs.setIdx self.interiors t'11 t'13 } : (Gen.outside.GeoPolygon α))
      | .error _ => pure ()
      interiors_result := Except.map (fun _ => ()) t'14
  for t'16 in Rs.rangeI 0 (Int.ofNat self.interiors.size) do
    let t'19 := t'16
    let t'21 := Gen.outside.GeoLineString.close (α := α) (Rs.idx self.interiors t'19)
    self := ({ self with interiors := Rs.setIdx self.interiors t'19 t'21 } : (Gen.outside.GeoPolygon α))
  let t'22 ← interiors_result
  return self

@[nospecialize] def Gen.outside.GeoMultiPolygon.transform {α : Type} [Num α] (self : (Gen.outside.GeoMultiPolygon α)) (proj : (Gen.proj.Proj α)) : (Except Gen.proj.ProjError (Gen.outside.GeoMultiPolygon α)) := do
  let mut self := self
  for t'2 in Rs.rangeI 0 (Int.ofNat self.f0.size) do
    let t'5 := t'2
    let t'7 ← Gen.outside.GeoPolygon.transform (α := α) (Rs.idx self.f0 t'5) proj
    self := ({ self with f0 := Rs.setIdx self.f0 t'5 t'7 } : (Gen.outside.GeoMultiPolygon α))
  return self

@[nospecialize] def Gen.outside.GeoPoint.transform {α : Type} [Num α] (self : (Gen.outside.GeoPoint α)) (proj : (Gen.proj.Proj α)) : (Except Gen.proj.ProjError (Gen.outside.GeoPoint α)) := do
  let mut self := self
  let t'3 := Gen.outside.GeoCoord.transform (α := α) self.f0 proj
  match t'3 with
  | .ok t'2 =>
    self := ({ self with f0 := t'2 } : (Gen.outside.GeoPoint α))
  | .error _ => pure ()
  Except.map (fun _ => ()) t'3
  return self

@[nospecialize] def Gen.outside.GeoRect.transform {α : Type} [Num α] (self : (Gen.outside.GeoRect α)) (proj : (Gen.proj.Proj α)) : (Except Gen.proj.ProjError (Gen.outside.GeoRect α)) := do
  let mut self := self
  let t'1 ← (Gen.geo_impl.convert (α := α)) proj (Gen.outside.GeoRect.min'' (α := α) self)
  let t'2 ← (Gen.geo_impl.convert (α := α)) proj (Gen.outside.GeoRect.max'' (α := α) self)
  let converted := (Gen.outside.GeoRect.new (α := α)) t'1 t'2
  self := converted
  return self

@[nospecialize] def Gen.outside.GeoTriangle.transform {α : Type} [Num α] (self : (Gen.outside.GeoTriangle α)) (proj : (Gen.proj.Proj α)) : (Except Gen.proj.ProjError (Gen.outside.GeoTriangle α)) := do
  let mut self := self
  let t'1 ← (Gen.geo_impl.convert (α := α)) proj (Gen.outside.GeoTriangle.v1 (α := α) self)
  let first := t'1
  let t'2 ← (Gen.geo_impl.convert (α := α)) proj (Gen.outside.GeoTriangle.v2 (α := α) self)
  let second := t'2
  let t'3 ← (Gen.geo_impl.convert (α := α)) proj (Gen.outside.GeoTriangle.v3 (α := α) self)
  let third := t'3
  self := (Gen.outside.GeoTriangle.unchecked_winding (α := α)) first second third
  return self

set_option genInjectivity false in
set_option genSizeOf false in
structure Gen.outside.GeoGeometry.transform.Cycle (α : Type) [Num α] where
  outside_GeoGeometry_transform : ∀ (self : (Gen.outside.GeoGeometry α)) (proj : (Gen.proj.Proj α)), (Except Gen.proj.ProjError (Gen.outside.GeoGeometry α))
  outside_GeoGeometryCollection_transform : ∀ (self : (Gen.outside.GeoGeometryCollection α)) (proj : (Gen.proj.Proj α)), (Except Gen.proj.ProjError (Gen.outside.GeoGeometryCollection α))

@[nospecialize] def Gen.outside.GeoGeometry.transform.once {α : Type} [Num α] (rec' : Unit → Gen.outside.GeoGeometry.transform.Cycle α) (self : (Gen.outside.GeoGeometry α)) (proj : (Gen.proj.Proj α)) : (Except Gen.proj.ProjError (Gen.outside.GeoGeometry α)) := do
  let mut self := self
  match self with
  | Gen.outside.GeoGeometry.Point geometry =>
    let mut geometry := geometry
    let t'4 := Gen.outside.GeoPoint.transform (α := α) geometry proj
    match t'4 with
    | .ok t'3 =>
      geometry := t'3
      self := Gen.outside.GeoGeometry.Point geometry
    | .error _ => pure ()
    Except.map (fun _ => ()) t'4
    return self
  | Gen.outside.GeoGeometry.Line geometry =>
    let mut geometry := geometry
    let t'8 := Gen.outside.GeoLine.transform (α := α) geometry proj
    match t'8 with
    | .ok t'7 =>
      geometry := t'7
      self := Gen.outside.GeoGeometry.Line geometry
    | .error _ => pure ()
    Except.map (fun _ => ()) t'8
    return self
  | Gen.outside.GeoGeometry.LineString geometry =>
    let mut geometry := geometry
    let t'12 := Gen.outside.GeoLineString.transform (α := α) geometry proj
    match t'12 with
    | .ok t'11 =>
      geometry := t'11
      self := Gen.outside.GeoGeometry.LineString geometry
    | .error _ => pure ()
    Except.map (fun _ => ()) t'12
    return self
  | Gen.outside.GeoGeometry.Polygon geometry =>
    let mut geometry := geometry
    let t'16 := Gen.outside.GeoPolygon.transform (α := α) geometry proj
    match t'16 with
    | .ok t'15 =>
      geometry := t'15
      self := Gen.outside.GeoGeometry.Polygon geometry
    | .error _ => pure ()
    Except.map (fun _ => ()) t'16
    return self
  | Gen.outside.GeoGeometry.MultiPoint geometry =>
    let mut geometry := geometry
    let t'20 := Gen.outside.GeoMultiPoint.transform (α := α) geometry proj
    match t'20 with
    | .ok t'19 =>
      geometry := t'19
      self := Gen.outside.GeoGeometry.MultiPoint geometry
    | .error _ => pure ()
    Except.map (fun _ => ()) t'20
    return self
  | Gen.outside.GeoGeometry.MultiLineString geometry =>
    let mut geometry := geometry
    let t'24 := Gen.outside.GeoMultiLineString.transform (α := α) geometry proj
    match t'24 with
    | .ok t'23 =>
      geometry := t'23
      self := Gen.outside.GeoGeometry.MultiLineString geometry
    | .error _ => pure ()
    Except.map (fun _ => ()) t'24
    return self
  | Gen.outside.GeoGeometry.MultiPolygon geometry =>
    let mut geometry := geometry
    let t'28 := Gen.outside.GeoMultiPolygon.transform (α := α) geometry proj
    match t'28 with
    | .ok t'27 =>
      geometry := t'27
      self := Gen.outside.GeoGeometry.MultiPolygon geometry
    | .error _ => pure ()
    Except.map (fun _ => ()) t'28
    return self
  | Gen.outside.GeoGeometry.GeometryCollection geometry =>
    let mut geometry := geometry
    let t'32 := (rec' ()).outside_GeoGeometryCollection_transform geometry proj
    match t'32 with
    | .ok t'31 =>
      geometry := t'31
      self := Gen.outside.GeoGeometry.GeometryCollection geometry
    | .error _ => pure ()
    Except.map (fun _ => ()) t'32
    return self
  | Gen.outside.GeoGeometry.Rect geometry =>
    let mut geometry := geometry
    let t'36 := Gen.outside.GeoRect.transform (α := α) geometry proj
    match t'36 with
    | .ok t'35 =>
      geometry := t'35
      self := Gen.outside.GeoGeometry.Rect geometry
    | .error _ => pure ()
    Except.map (fun _ => ()) t'36
    return self
  | Gen.outside.GeoGeometry.Triangle geometry =>
    let mut geometry := geometry
    let t'40 := Gen.outside.GeoTriangle.transform (α := α) geometry proj
    match t'40 with
    | .ok t'39 =>
      geometry := t'39
      self := Gen.outside.GeoGeometry.Triangle geometry
    | .error _ => pure ()
    Except.map (fun _ => ()) t'40
    return self

@[nospecialize] def Gen.outside.GeoGeometryCollection.transform.once {α : Type} [Num α] (rec' : Unit → Gen.outside.GeoGeometry.transform.Cycle α) (self : (Gen.outside.GeoGeometryCollection α)) (proj : (Gen.proj.Proj α)) : (Except Gen.proj.ProjError (Gen.outside.GeoGeometryCollection α)) := do
  let mut self := self
  for t'2 in Rs.rangeI 0 (Int.ofNat self.f0.size) do
    let t'5 := t'2
    let t'7 ← (rec' ()).outside_GeoGeometry_transform (Rs.idx self.f0 t'5) proj
    self := ({ self with f0 := Rs.setIdx self.f0 t'5 t'7 } : (Gen.outside.GeoGeometryCollection α))
  return self

@[nospecialize] def Gen.outside.GeoGeometry.transform.deep {α : Type} [Num α] (n : Nat) : Unit → Gen.outside.GeoGeometry.transform.Cycle α :=
  match n with
  | 0 => fun _ => {
      outside_GeoGeometry_transform := fun self proj => default
      outside_GeoGeometryCollection_transform := fun self proj => default
    }
  | n + 1 => fun _ => {
      outside_GeoGeometry_transform := fun self proj => Gen.outside.GeoGeometry.transform.once (α := α) (Gen.outside.GeoGeometry.transform.deep (α := α) n) self proj
      outside_GeoGeometryCollection_transform := fun self proj => Gen.outside.GeoGeometryCollection.transform.once (α := α) (Gen.outside.GeoGeometry.transform.deep (α := α) n) self proj
    }

@[nospecialize] def Gen.outside.GeoGeometry.transform {α : Type} [Num α] (self : (Gen.outside.GeoGeometry α)) (proj : (Gen.proj.Proj α)) : (Except Gen.proj.ProjError (Gen.outside.GeoGeometry α)) :=
  Gen.outside.GeoGeometry.transform.once (α := α) (Gen.outside.GeoGeometry.transform.deep (α := α) Rs.loopFuel) self proj

@[nospecialize] def Gen.outside.GeoGeometryCollection.transform {α : Type} [Num α] (self : (Gen.outside.GeoGeometryCollection α)) (proj : (Gen.proj.Proj α)) : (Except Gen.proj.ProjError (Gen.outside.GeoGeometryCollection α)) :=
  Gen.outside.GeoGeometryCollection.transform.once (α := α) (Gen.outside.GeoGeometry.transform.deep (α := α) Rs.loopFuel) self proj

@[nospecialize] def Gen.outside.GeoGeometry.transformed {α : Type} [Num α] (self : (Gen.outside.GeoGeometry α)) (proj : (Gen.proj.Proj α)) : (Except Gen.proj.ProjError (Gen.outside.GeoGeometry α)) := do
  let mut output := self
  let t'2 ← Gen.outside.GeoGeometry.transform (α := α) output proj
  output := t'2
  return output

@[nospecialize] def Gen.outside.GeoGeometryCollection.transformed {α : Type} [Num α] (self : (Gen.outside.GeoGeometryCollection α)) (proj : (Gen.proj.Proj α)) : (Except Gen.proj.ProjError (Gen.outside.GeoGeometryCollection α)) := do
  let mut output := self
  let t'2 ← Gen.outside.GeoGeometryCollection.transform (α := α) output proj
  output := t'2
  return output

@[nospecialize] def Gen.outside.GeoLine.transformed {α : Type} [Num α] (self : (Gen.outside.GeoLine α)) (proj : (Gen.proj.Proj α)) : (Except Gen.proj.ProjError (Gen.outside.GeoLine α)) := do
  let mut output := self
  let t'2 ← Gen.outside.GeoLine.transform (α := α) output proj
  output := t'2
  return output

@[nospecialize] def Gen.outside.GeoLineString.transformed {α : Type} [Num α] (self : (Gen.outside.GeoLineString α)) (proj : (Gen.proj.Proj α)) : (Except Gen.proj.ProjError (Gen.outside.GeoLineString α)) := do
  let mut output := self
  let t'2 ← Gen.outside.GeoLineString.transform (α := α) output proj
  output := t'2
  return output

@[nospecialize] def Gen.outside.GeoMultiLineString.transformed {α : Type} [Num α] (self : (Gen.outside.GeoMultiLineString α)) (proj : (Gen.proj.Proj α)) : (Except Gen.proj.ProjError (Gen.outside.GeoMultiLineString α)) := do
  let mut output := self
  let t'2 ← Gen.outside.GeoMultiLineString.transform (α := α) output proj
  output := t'2
  return output

@[nospecialize] def Gen.outside.GeoMultiPoint.transformed {α : Type} [Num α] (self : (Gen.outside.GeoMultiPoint α)) (proj : (Gen.proj.Proj α)) : (Except Gen.proj.ProjError (Gen.outside.GeoMultiPoint α)) := do
  let mut output := self
  let t'2 ← Gen.outside.GeoMultiPoint.transform (α := α) output proj
  output := t'2
  return output

@[nospecialize] def Gen.outside.GeoMultiPolygon.transformed {α : Type} [Num α] (self : (Gen.outside.GeoMultiPolygon α)) (proj : (Gen.proj.Proj α)) : (Except Gen.proj.ProjError (Gen.outside.GeoMultiPolygon α)) := do
  let mut output := self
  let t'2 ← Gen.outside.GeoMultiPolygon.transform (α := α) output proj
  output := t'2
  return output

@[nospecialize] def Gen.outside.GeoPoint.transformed {α : Type} [Num α] (self : (Gen.outside.GeoPoint α)) (proj : (Gen.proj.Proj α)) : (Except Gen.proj.ProjError (Gen.outside.GeoPoint α)) := do
  let mut output := self
  let t'2 ← Gen.outside.GeoPoint.transform (α := α) output proj
  output := t'2
  return output

@[nospecialize] def Gen.outside.GeoPolygon.transformed {α : Type} [Num α] (self : (Gen.outside.GeoPolygon α)) (proj : (Gen.proj.Proj α)) : (Except Gen.proj.ProjError (Gen.outside.GeoPolygon α)) := do
  let mut output := self
  let t'2 ← Gen.outside.GeoPolygon.transform (α := α) output proj
  output := t'2
  return output

@[nospecialize] def Gen.outside.GeoRect.transformed {α : Type} [Num α] (self : (Gen.outside.GeoRect α)) (proj : (Gen.proj.Proj α)) : (Except Gen.proj.ProjError (Gen.outside.GeoRect α)) := do
  let mut output := self
  let t'2 ← Gen.outside.GeoRect.transform (α := α) output proj
  output := t'2
  return output

@[nospecialize] def Gen.outside.GeoTriangle.transformed {α : Type} [Num α] (self : (Gen.outside.GeoTriangle α)) (proj : (Gen.proj.Proj α)) : (Except Gen.proj.ProjError (Gen.outside.GeoTriangle α)) := do
  let mut output := self
  let t'2 ← Gen.outside.GeoTriangle.transform (α := α) output proj
  output := t'2
  return output

end ProjModel
