-- Written by formal/extract from src/proj.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.gpu.array.s00
import ProjModel.Gen.gpu.array.s02
import ProjModel.Gen.gpu.array.s19
import ProjModel.Gen.gpu.device.s00
import ProjModel.Gen.gpu.device.s01
import ProjModel.Gen.gpu.program
import ProjModel.Gen.proj.proj_export.s19
import ProjModel.Gen.proj.s00
import ProjModel.Gen.proj.s01
import ProjModel.Gen.proj.s05

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.proj.Proj.convert_array_gpu_in {α : Type} [Num α] (self : (Gen.proj.Proj α)) (points : (Array (α × α))) (direction : Gen.proj.Direction) (gpu : Gen.gpu.device.GpuContext) : (Except Gen.proj.ProjError (((Array (α × α)) × Gen.gpu.array.GpuReport) × (Array (α × α)))) := do
  let mut points := points
  let total := Int.ofNat points.size
  let mut report : Gen.gpu.array.GpuReport := (default : Gen.gpu.array.GpuReport)
  if total < (Gen.gpu.device.GpuContext.options' (α := α) gpu).min_points then
    let t'3 := Gen.gpu.array.all_on_cpu (α := α) self points direction report Gen.gpu.array.Fallback.TooFewPoints
    match t'3 with
    | .ok (t'1, t'2) =>
      points := t'2
    | .error _ => pure ()
    let t'4 ← Except.map (fun x => x.1) t'3
    return (t'4, points)
  let mut t'5 : (Gen.gpu.program.GpuProgram α) := default
  let t'6 := Gen.proj.Proj.gpu_program (α := α) self direction
  match t'6 with
  | some program =>
    if ((Gen.gpu.program.GpuProgram.has_projection (α := α) program) = true) then
      t'5 := program
    else
      match t'6 with
      | _ =>
        let t'9 := Gen.gpu.array.all_on_cpu (α := α) self points direction report Gen.gpu.array.Fallback.Unsupported
        match t'9 with
        | .ok (t'7, t'8) =>
          points := t'8
        | .error _ => pure ()
        let t'10 ← Except.map (fun x => x.1) t'9
        return (t'10, points)
  | _ =>
    match t'6 with
    | _ =>
      let t'13 := Gen.gpu.array.all_on_cpu (α := α) self points direction report Gen.gpu.array.Fallback.Unsupported
      match t'13 with
      | .ok (t'11, t'12) =>
        points := t'12
      | .error _ => pure ()
      let t'14 ← Except.map (fun x => x.1) t'13
      return (t'14, points)
  let program := t'5
  for point in points do
    let t'15 ← (Except.ok point.1 : Except Gen.proj.ProjError α)
    let t'16 ← (Except.ok point.2 : Except Gen.proj.ProjError α)
  let encoded := Gen.gpu.program.GpuProgram.encode (α := α) program
  let blocks := Int.tdiv (total + (Gen.gpu.device.GpuContext.chunk_points' (α := α) gpu) - 1) (Gen.gpu.device.GpuContext.chunk_points' (α := α) gpu)
  let mut t'17 : Gen.gpu.device.Session := default
  match Gen.gpu.device.GpuContext.session (α := α) gpu encoded total (Rs.imin blocks (Gen.gpu.device.IN_FLIGHT (α := α) : Int)) with
  | .ok session =>
    t'17 := session
  | .error why =>
    let t'20 := Gen.gpu.array.all_on_cpu (α := α) self points direction report (Gen.gpu.array.Fallback.Device why)
    match t'20 with
    | .ok (t'18, t'19) =>
      points := t'19
    | .error _ => pure ()
    let t'21 ← Except.map (fun x => x.1) t'20
    return (t'21, points)
  let mut session := t'17
  let chunk := Gen.gpu.device.Session.capacity' (α := α) session
  let mut flights : (Array (Int × Gen.gpu.device.Flight)) := #[]
  let mut narrowing : (Option Gen.proj.ProjError) := none
  let mut settled := (0 : Int)
  let mut next := (0 : Int)
  let mut failed : (Option String) := none
  for _ in [0:Rs.loopFuel] do
    if (next < total) ∧ ((Gen.gpu.device.Session.has_room (α := α) session) = true) then
      let end' := Rs.imin (next + chunk) total
      let block := Rs.slice points next end'
      let source := fun (i : Int) => #[(Except.ok (Rs.idx block i).1 : Except Gen.proj.ProjError α).toOption.getD (Num.nan : α), (Except.ok (Rs.idx block i).2 : Except Gen.proj.ProjError α).toOption.getD (Num.nan : α)]
      let t'24 := Gen.gpu.device.Session.send (α := α) session source (end' - next)
      match t'24 with
      | .ok (t'22, t'23) =>
        session := t'23
      | .error _ => pure ()
      match Except.map (fun x => x.1) t'24 with
      | .ok flight =>
        flights := flights.push (next, flight)
      | .error why =>
        failed := some why
        break
      next := end'
      continue
    if flights.isEmpty = true then
      break
    let t'25 := (0 : Int)
    let t'26 := Rs.idx flights t'25
    flights := flights.eraseIdxIfInBounds t'25.toNat
    let (start, flight) := t'26
    let end' := Rs.imin (start + chunk) total
    let precision := Gen.gpu.device.Session.precision (α := α) session
    let t'29 := Gen.gpu.device.Session.receive (α := α) session flight
    match t'29 with
    | .ok (t'27, t'28) =>
      session := t'28
    | .error _ => pure ()
    match Except.map (fun x => x.1) t'29 with
    | .ok (Gen.gpu.device.Block.Done, bytes) =>
      let share := (Gen.gpu.device.share (α := α)) (Gen.gpu.device.GpuContext.threads (α := α) gpu) (end' - start)
      let (t'30, t'31) := Gen.gpu.array.land (α := α) (Rs.slice points start end') bytes precision share
      points := Rs.blit points start t'31
      match t'30 with
      | some error =>
        narrowing := narrowing.orElse fun _ => some error
      | _ =>
        pure ()
      report := ({ report with gpu_points := report.gpu_points + (end' - start) } : Gen.gpu.array.GpuReport)
    | .ok (Gen.gpu.device.Block.Flagged, _) =>
      let (t'33, t'34) ← Gen.gpu.array.cpu_block (α := α) self (Rs.slice points start end') direction narrowing
      points := Rs.blit points start t'33
      narrowing := t'34
      report := ({ report with cpu_points := report.cpu_points + (end' - start) } : Gen.gpu.array.GpuReport)
      report := ({ report with fallback := report.fallback.orElse fun _ => some Gen.gpu.array.Fallback.Flagged } : Gen.gpu.array.GpuReport)
    | .error why =>
      failed := some why
      break
    settled := end'
  match failed with
  | some why =>
    let (t'37, t'38) ← Gen.gpu.array.cpu_block (α := α) self (Rs.slice points settled (Int.ofNat points.size)) direction narrowing
    points := Rs.blit points settled t'37
    narrowing := t'38
    report := ({ report with cpu_points := report.cpu_points + (total - settled) } : Gen.gpu.array.GpuReport)
    report := ({ report with fallback := report.fallback.orElse fun _ => some (Gen.gpu.array.Fallback.Device why) } : Gen.gpu.array.GpuReport)
  | _ =>
    pure ()
  match narrowing with
  | some error =>
    throw error
  | none =>
    return ((points, report), points)

@[nospecialize] def Gen.proj.Proj.convert_array_gpu {α : Type} [Num α] (self : (Gen.proj.Proj α)) (points : (Array (α × α))) (gpu : Gen.gpu.device.GpuContext) : (Except Gen.proj.ProjError (((Array (α × α)) × Gen.gpu.array.GpuReport) × (Array (α × α)))) := do
  let mut points := points
  let t'3 := Gen.proj.Proj.convert_array_gpu_in (α := α) self points Gen.proj.Direction.Forward gpu
  match t'3 with
  | .ok (t'1, t'2) =>
    points := t'2
  | .error _ => pure ()
  let t'4 ← Except.map (fun x => x.1) t'3
  return (t'4, points)

@[nospecialize] def Gen.proj.Proj.to_projjson {α : Type} [Num α] (self : (Gen.proj.Proj α)) (multiline : (Option Bool)) (indentation_width : (Option Int)) (schema : (Option String)) : (Except Gen.proj.ProjError String) :=
  (Gen.proj.proj_export.to_projjson (α := α)) self multiline indentation_width schema

end ProjModel
