-- Written by formal/extract from src/projections/legacy.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.ellipsoid
import ProjModel.Gen.engine.legacy.s00
import ProjModel.Gen.engine.s00

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

def Gen.engine.legacy.swapped {α : Type} [Num α] (params : Gen.engine.Params) : Bool :=
  (Option.map (fun (text : String) => decide (text ≠ "enu")) (Gen.engine.Params.text (α := α) params "axis")).getD false

def Gen.engine.legacy.applies {α : Type} [Num α] (name : String) (params : Gen.engine.Params) : Bool := Id.run do
  if (match name with | "helmert" | "hgridshift" | "vgridshift" | "gridshift" | "xyzgridshift" | "cart" | "geocent" | "axisswap" | "molodensky" | "molobadekas" | "push" | "pop" | "set" | "unitconvert" | "deformation" | "defmodel" | "tinshift" | "affine" | "noop" => true | _ => false) = true then
    return false
  return (((Gen.engine.Params.flag (α := α) params "towgs84") || (Gen.engine.Params.flag (α := α) params "nadgrids")) || (Gen.engine.Params.flag (α := α) params "geoidgrids")) || ((Gen.engine.legacy.swapped (α := α)) params)

def Gen.engine.legacy.local_cart {α : Type} [Num α] (params : Gen.engine.Params) (frame : (Gen.engine.Frame α)) : String := Id.run do
  match Gen.engine.Params.text (α := α) params "ellps" with
  | some name =>
    return "+proj=cart +ellps=" ++ name
  | _ =>
    pure ()
  let earth := frame.earth
  if Num.eq (Gen.ellipsoid.Ellipsoid.flattening (α := α) earth) (0.0 : α) then
    return "+proj=cart +R=" ++ ((Gen.engine.legacy.number (α := α)) (Gen.ellipsoid.Ellipsoid.a' (α := α) earth))
  else
    return "+proj=cart +a=" ++ ((Gen.engine.legacy.number (α := α)) (Gen.ellipsoid.Ellipsoid.a' (α := α) earth)) ++ " +rf=" ++ ((Gen.engine.legacy.number (α := α)) ((1.0 : α) / (Gen.ellipsoid.Ellipsoid.flattening (α := α) earth)))

def Gen.engine.legacy.one_by_one {α : Type} [Num α] (coords : (Array (Gen.engine.Coord α))) (failed : (Array (Option Gen.engine.TransformError))) (step : ((Gen.engine.Coord α) → (Except Gen.engine.TransformError (Gen.engine.Coord α)))) : ((Array (Gen.engine.Coord α)) × (Array (Option Gen.engine.TransformError))) := Id.run do
  let mut coords := coords
  let mut failed := failed
  for t'2 in Rs.rangeI 0 (Rs.imin (Int.ofNat coords.size) (Int.ofNat failed.size)) do
    let t'5 := t'2
    let t'8 := t'2
    if (Rs.idx failed t'8).isNone = true then
      match step (Rs.idx coords t'5) with
      | .ok out =>
        coords := Rs.setIdx coords t'5 out
      | .error error =>
        failed := Rs.setIdx failed t'8 (some error)
  return (coords, failed)

end ProjModel
