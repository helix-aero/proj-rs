-- Written by formal/extract from src/projections/airocean.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.engine.s00
import ProjModel.Gen.projections.airocean.s00

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.projections.airocean.Airocean.forward {α : Type} [Num α] (self : (Gen.projections.airocean.Airocean α)) (lam : α) (phi : α) : (Except Gen.engine.TransformError (α × α)) := do
  let lat := Gen.projections.airocean.Airocean.to_geocentric (α := α) self phi
  let point := ({ x := (Num.cos lat) * (Num.cos lam), y := (Num.cos lat) * (Num.sin lam), z := Num.sin lat } : (Gen.projections.airocean.Xyz α))
  let mut face := (23 : Int)
  for i in Rs.rangeI (0 : Int) (23 : Int) do
    if ((Gen.projections.airocean.in_face (α := α)) point (Rs.idx (Gen.projections.airocean.ICO_FACES (α := α) : (Array (Gen.projections.airocean.Face α))) i)) = true then
      face := i
      break
  if face = (23 : Int) then
    throw Gen.engine.TransformError.OutsideDomain
  let center := Rs.idx (Gen.projections.airocean.ICO_CENTERS (α := α) : (Array (Gen.projections.airocean.Xyz α))) face
  let normal := Rs.idx (Gen.projections.airocean.ICO_NORMALS (α := α) : (Array (Gen.projections.airocean.Xyz α))) face
  let scale := (1.0 : α) - (((Gen.projections.airocean.dot (α := α)) center normal) / ((Gen.projections.airocean.dot (α := α)) point normal))
  let ico := ({ x := point.x - (scale * point.x), y := point.y - (scale * point.y), z := point.z - (scale * point.z) } : (Gen.projections.airocean.Xyz α))
  let m := Rs.idx self.ico_air face
  return (((((Rs.idx (Rs.idx m (0 : Int)) (0 : Int)) * ico.x) + ((Rs.idx (Rs.idx m (0 : Int)) (1 : Int)) * ico.y)) + ((Rs.idx (Rs.idx m (0 : Int)) (2 : Int)) * ico.z)) + (Rs.idx (Rs.idx m (0 : Int)) (3 : Int)), ((((Rs.idx (Rs.idx m (1 : Int)) (0 : Int)) * ico.x) + ((Rs.idx (Rs.idx m (1 : Int)) (1 : Int)) * ico.y)) + ((Rs.idx (Rs.idx m (1 : Int)) (2 : Int)) * ico.z)) + (Rs.idx (Rs.idx m (1 : Int)) (3 : Int)))

@[nospecialize] def Gen.projections.airocean.Airocean.inverse {α : Type} [Num α] (self : (Gen.projections.airocean.Airocean α)) (x : α) (y : α) : (Except Gen.engine.TransformError (α × α)) := do
  let flat := ({ x := x, y := y, z := (1.0 : α) } : (Gen.projections.airocean.Xyz α))
  let mut face := (23 : Int)
  for i in Rs.rangeI (0 : Int) (23 : Int) do
    if ((Gen.projections.airocean.in_face (α := α)) flat (Rs.idx self.air_faces i)) = true then
      face := i
      break
  if face = (23 : Int) then
    throw Gen.engine.TransformError.OutsideDomain
  let m := Rs.idx self.air_ico face
  let sphere := ({ x := (((Rs.idx (Rs.idx m (0 : Int)) (0 : Int)) * x) + ((Rs.idx (Rs.idx m (0 : Int)) (1 : Int)) * y)) + (Rs.idx (Rs.idx m (0 : Int)) (3 : Int)), y := (((Rs.idx (Rs.idx m (1 : Int)) (0 : Int)) * x) + ((Rs.idx (Rs.idx m (1 : Int)) (1 : Int)) * y)) + (Rs.idx (Rs.idx m (1 : Int)) (3 : Int)), z := (((Rs.idx (Rs.idx m (2 : Int)) (0 : Int)) * x) + ((Rs.idx (Rs.idx m (2 : Int)) (1 : Int)) * y)) + (Rs.idx (Rs.idx m (2 : Int)) (3 : Int)) } : (Gen.projections.airocean.Xyz α))
  let norm := Num.sqrt (((sphere.x * sphere.x) + (sphere.y * sphere.y)) + (sphere.z * sphere.z))
  let q := sphere.x / norm
  let r := sphere.y / norm
  let s := sphere.z / norm
  let phi := Gen.projections.airocean.Airocean.to_geodetic (α := α) self ((Num.acos (-s)) - (Rs.fracPi2 : α))
  return (Num.atan2 r q, phi)

@[nospecialize] def Gen.projections.airocean.Airocean.toKernel {α : Type} [Num α] (self : (Gen.projections.airocean.Airocean α)) : (Gen.engine.Kernel α) :=
  let base : (Gen.engine.Kernel α) := { (default : (Gen.engine.Kernel α)) with forward := Gen.projections.airocean.Airocean.forward (α := α) self, inverse := Gen.projections.airocean.Airocean.inverse (α := α) self }
  base

end ProjModel
