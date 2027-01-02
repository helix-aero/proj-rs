-- Written by formal/extract from src/geo_impl.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.outside.s00
import ProjModel.Gen.proj.s01
import ProjModel.Gen.proj.s05
import ProjModel.Gen.proj.s18

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.geo_impl.convert {α : Type} [Num α] (proj : (Gen.proj.Proj α)) (point : (Gen.outside.GeoCoord α)) : (Except Gen.proj.ProjError (Gen.outside.GeoCoord α)) := do
  let t'1 ← Gen.proj.Proj.convert (α := α) proj (point.x, point.y)
  let (x, y) := t'1
  return ({ x := x, y := y } : (Gen.outside.GeoCoord α))

@[nospecialize] def Gen.geo_impl.convert_array {α : Type} [Num α] (proj : (Gen.proj.Proj α)) (points : (Array (Gen.outside.GeoCoord α))) : (Except Gen.proj.ProjError (Array (Gen.outside.GeoCoord α))) := do
  let mut points := points
  let mut pairs := points.map (fun (p : (Gen.outside.GeoCoord α)) => (p.x, p.y))
  let t'3 := Gen.proj.Proj.convert_array (α := α) proj pairs
  match t'3 with
  | .ok (t'1, t'2) =>
    pairs := t'2
  | .error _ => pure ()
  let result := Except.map (fun (_ : (Array (α × α))) => ()) (Except.map (fun x => x.1) t'3)
  points := pairs.map (fun (p : (α × α)) => ({ x := p.1, y := p.2 } : (Gen.outside.GeoCoord α)))
  result
  return points

end ProjModel
