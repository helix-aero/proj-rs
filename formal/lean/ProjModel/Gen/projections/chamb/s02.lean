-- Written by formal/extract from src/projections/chamb.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.angle
import ProjModel.Gen.engine.s00
import ProjModel.Gen.engine.s01
import ProjModel.Gen.projections.chamb.s00
import ProjModel.Gen.projections.chamb.s01

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.projections.chamb.Chamb.toKernel {α : Type} [Num α] (self : (Gen.projections.chamb.Chamb α)) : (Gen.engine.Kernel α) :=
  let base : (Gen.engine.Kernel α) := { (default : (Gen.engine.Kernel α)) with forward := Gen.projections.chamb.Chamb.forward (α := α) self, inverse := Gen.projections.chamb.Chamb.inverse (α := α) self }
  { base with gpu_kernel := Gen.engine.Kernel.gpu_kernel' (α := α) base }

@[nospecialize] def Gen.projections.chamb.build {α : Type} [Num α] (name : String) (params : Gen.engine.Params) (frame : (Gen.engine.Frame α)) : (Except Gen.engine.CreateError (Option (Gen.engine.Step α))) := do
  if name ≠ "chamb" then
    return none
  let mut station := Array.replicate (Int.toNat (3 : Int)) ({ phi := (0.0 : α), lam := (0.0 : α), cosphi := (1.0 : α), sinphi := (0.0 : α), distance := (0.0 : α), azimuth := (0.0 : α), x := (0.0 : α), y := (0.0 : α) } : (Gen.projections.chamb.Station α))
  for t'2 in Rs.rangeI 0 (Int.ofNat station.size) do
    let index := t'2
    let t'5 := t'2
    let lat_key := Rs.idx #["lat_1", "lat_2", "lat_3"] index
    let lon_key := Rs.idx #["lon_1", "lon_2", "lon_3"] index
    let t'6 ← Gen.engine.Params.radians (α := α) params lat_key
    station := Rs.setIdx station t'5 ({ (Rs.idx station t'5) with phi := t'6.getD (0.0 : α) } : (Gen.projections.chamb.Station α))
    let t'7 ← Gen.engine.Params.radians (α := α) params lon_key
    let lon := t'7.getD (0.0 : α)
    station := Rs.setIdx station t'5 ({ (Rs.idx station t'5) with lam := (Gen.angle.adjlon (α := α)) (lon - frame.lam0) } : (Gen.projections.chamb.Station α))
    station := Rs.setIdx station t'5 ({ (Rs.idx station t'5) with cosphi := Num.cos (Rs.idx station t'5).phi } : (Gen.projections.chamb.Station α))
    station := Rs.setIdx station t'5 ({ (Rs.idx station t'5) with sinphi := Num.sin (Rs.idx station t'5).phi } : (Gen.projections.chamb.Station α))
  for index in Rs.rangeI (0 : Int) (3 : Int) do
    let next := if index = (2 : Int) then (0 : Int) else (index + (1 : Int))
    let t'8 ← Except.mapError (fun (_ : Gen.engine.TransformError) => Gen.engine.CreateError.IllegalValue "lat_1") ((Gen.projections.chamb.vect (α := α)) ((Rs.idx station next).phi - (Rs.idx station index).phi) (Rs.idx station index).cosphi (Rs.idx station index).sinphi (Rs.idx station next).cosphi (Rs.idx station next).sinphi ((Rs.idx station next).lam - (Rs.idx station index).lam))
    let leg := t'8
    if Num.eq leg.1 (0.0 : α) then
      throw (Gen.engine.CreateError.IllegalValue "lat_1")
    station := Rs.setIdx station index ({ (Rs.idx station index) with distance := leg.1 } : (Gen.projections.chamb.Station α))
    station := Rs.setIdx station index ({ (Rs.idx station index) with azimuth := leg.2 } : (Gen.projections.chamb.Station α))
  let t'9 ← Except.mapError (fun (_ : Gen.engine.TransformError) => Gen.engine.CreateError.IllegalValue "lat_1") ((Gen.projections.chamb.lc (α := α)) (Rs.idx station (0 : Int)).distance (Rs.idx station (2 : Int)).distance (Rs.idx station (1 : Int)).distance)
  let beta_0 := t'9
  let t'10 ← Except.mapError (fun (_ : Gen.engine.TransformError) => Gen.engine.CreateError.IllegalValue "lat_1") ((Gen.projections.chamb.lc (α := α)) (Rs.idx station (0 : Int)).distance (Rs.idx station (1 : Int)).distance (Rs.idx station (2 : Int)).distance)
  let beta_1 := t'10
  let beta_2 := (Num.pi : α) - beta_0
  station := Rs.setIdx station (0 : Int) ({ (Rs.idx station (0 : Int)) with y := (Rs.idx station (2 : Int)).distance * (Num.sin beta_0) } : (Gen.projections.chamb.Station α))
  station := Rs.setIdx station (1 : Int) ({ (Rs.idx station (1 : Int)) with y := (Rs.idx station (0 : Int)).y } : (Gen.projections.chamb.Station α))
  let y := (2.0 : α) * (Rs.idx station (0 : Int)).y
  station := Rs.setIdx station (2 : Int) ({ (Rs.idx station (2 : Int)) with y := (0.0 : α) } : (Gen.projections.chamb.Station α))
  station := Rs.setIdx station (1 : Int) ({ (Rs.idx station (1 : Int)) with x := (0.5 : α) * (Rs.idx station (0 : Int)).distance } : (Gen.projections.chamb.Station α))
  station := Rs.setIdx station (0 : Int) ({ (Rs.idx station (0 : Int)) with x := -(Rs.idx station (1 : Int)).x } : (Gen.projections.chamb.Station α))
  station := Rs.setIdx station (2 : Int) ({ (Rs.idx station (2 : Int)) with x := (Rs.idx station (0 : Int)).x + ((Rs.idx station (2 : Int)).distance * (Num.cos beta_0)) } : (Gen.projections.chamb.Station α))
  let x := (Rs.idx station (2 : Int)).x
  return some ((Gen.engine.classic_step (α := α)) frame (Gen.projections.chamb.Chamb.toKernel (α := α) ({ station := station, x := x, y := y, beta_1 := beta_1, beta_2 := beta_2 } : (Gen.projections.chamb.Chamb α))))

end ProjModel
