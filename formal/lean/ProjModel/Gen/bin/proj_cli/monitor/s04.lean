-- Written by formal/extract from src/bin/support/proj_monitor.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.bin.dms
import ProjModel.Gen.bin.proj_cli.monitor.s00
import ProjModel.Gen.bin.proj_cli.monitor.s01
import ProjModel.Gen.bin.proj_cli.s00
import ProjModel.Gen.bin.proj_cli.s03
import ProjModel.Gen.dms
import ProjModel.Gen.engine.s00
import ProjModel.Gen.engine.s02
import ProjModel.Gen.listing

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.bin.proj_cli.monitor.figure {α : Type} [Num α] (job : (Gen.bin.proj_cli.Job α)) (options : (Gen.bin.proj_cli.Options α)) : String := Id.run do
  let (a, es) := Gen.engine.Operation.distance_ellipsoid (α := α) job.operation
  let number := options.oform.getD "%.3f"
  if Num.eq es (0.0 : α) then
    return "#Final Earth figure: sphere\n#  Radius: " ++ ((Gen.bin.proj_cli.monitor.fmt (α := α)) number a) ++ "\n"
  let flattening := (1.0 : α) / ((1.0 : α) - (Num.sqrt ((1.0 : α) - es)))
  return "#Final Earth figure: ellipsoid\n#  Major axis (a): " ++ ((Gen.bin.proj_cli.monitor.fmt (α := α)) number a) ++ "\n#  1/flattening: " ++ ((Gen.bin.proj_cli.monitor.fmt (α := α)) "%.6f" flattening) ++ "\n#  squared eccentricity: " ++ ((Gen.bin.proj_cli.monitor.fmt (α := α)) "%.12f" es) ++ "\n"

@[nospecialize] def Gen.bin.proj_cli.monitor.parameter_list {α : Type} [Num α] (job : (Gen.bin.proj_cli.Job α)) : String := Id.run do
  let parameters := Gen.engine.Operation.parameters' (α := α) job.operation
  let name := (parameters.findSome? (fun (parameter : Gen.engine.ParamUse) => Rs.stripPrefix parameter.text (Rs.pStr "proj="))).getD ""
  let description := (Option.map (fun (entry : Gen.listing.ProjectionEntry) => entry.description) ((Gen.listing.PROJECTIONS (α := α) : (Array Gen.listing.ProjectionEntry)).find? (fun (entry : Gen.listing.ProjectionEntry) => decide (entry.id' = name)))).getD ""
  let mut out := "#"
  for ch in Rs.chars description do
    out := out.push ch
    if ch = '\n' then
      out := out.push '#'
  out := out.push '\n'
  let t'2 := Gen.bin.proj_cli.monitor.push_list (α := α) out (parameters.filter (fun (parameter : Gen.engine.ParamUse) => parameter.used))
  out := t'2
  if (parameters.any (fun (parameter : Gen.engine.ParamUse) => !parameter.used)) = true then
    out := out ++ "#--- following specified but NOT used\n"
    let t'4 := Gen.bin.proj_cli.monitor.push_list (α := α) out (parameters.filter (fun (parameter : Gen.engine.ParamUse) => !parameter.used))
    out := t'4
  return out

@[nospecialize] def Gen.bin.proj_cli.monitor.block {α : Type} [Num α] (lam : α) (phi : α) (x : α) (y : α) (job : (Gen.bin.proj_cli.Job α)) (options : (Gen.bin.proj_cli.Options α)) : (Option String) := do
  let t'1 ← (Gen.engine.Operation.factors (α := α) job.operation lam phi).toOption
  let factors := t'1
  let number := options.oform.getD (if options.inverse = true then "%.3f" else "%.2f")
  let (x_label, y_label) := if job.axes.northing_first = true then ("Northing (y):  ", "Easting (x):   ") else ("Easting (x):   ", "Northing (y):  ")
  let h := factors.meridional_scale
  let k := factors.parallel_scale
  let s := factors.areal_scale
  some ("Longitude: " ++ ((Gen.bin.dms.rtodms (α := α)) lam options.dms (69 : Int) (87 : Int)) ++ " [ " ++ ((Gen.bin.proj_cli.monitor.fmt (α := α)) "%.11g" (lam * (Gen.bin.dms.RAD_TO_DEG (α := α) : α))) ++ " ]\nLatitude:  " ++ ((Gen.bin.dms.rtodms (α := α)) phi options.dms (78 : Int) (83 : Int)) ++ " [ " ++ ((Gen.bin.proj_cli.monitor.fmt (α := α)) "%.11g" (phi * (Gen.bin.dms.RAD_TO_DEG (α := α) : α))) ++ " ]\n" ++ x_label ++ ((Gen.bin.proj_cli.monitor.fmt (α := α)) number x) ++ "\n" ++ y_label ++ ((Gen.bin.proj_cli.monitor.fmt (α := α)) number y) ++ "\nMeridian scale (h) : " ++ ((Gen.bin.proj_cli.monitor.fmt (α := α)) "%.8f" h) ++ "  ( " ++ ((Gen.bin.proj_cli.monitor.fmt (α := α)) "%.4g" ((h - (1.0 : α)) * (100.0 : α))) ++ " % error )\nParallel scale (k) : " ++ ((Gen.bin.proj_cli.monitor.fmt (α := α)) "%.8f" k) ++ "  ( " ++ ((Gen.bin.proj_cli.monitor.fmt (α := α)) "%.4g" ((k - (1.0 : α)) * (100.0 : α))) ++ " % error )\nAreal scale (s):     " ++ ((Gen.bin.proj_cli.monitor.fmt (α := α)) "%.8f" s) ++ "  ( " ++ ((Gen.bin.proj_cli.monitor.fmt (α := α)) "%.4g" ((s - (1.0 : α)) * (100.0 : α))) ++ " % error )\nAngular distortion (w): " ++ ((Gen.bin.proj_cli.monitor.fmt (α := α)) "%.3f" (factors.angular_distortion * (Gen.bin.dms.RAD_TO_DEG (α := α) : α))) ++ "\nMeridian/Parallel angle: " ++ ((Gen.bin.proj_cli.monitor.fmt (α := α)) "%.5f" (factors.meridian_parallel_angle * (Gen.bin.dms.RAD_TO_DEG (α := α) : α))) ++ "\nConvergence : " ++ ((Gen.bin.dms.rtodms (α := α)) factors.meridian_convergence options.dms (0 : Int) (0 : Int)) ++ " [ " ++ ((Gen.bin.proj_cli.monitor.fmt (α := α)) "%.8f" (factors.meridian_convergence * (Gen.bin.dms.RAD_TO_DEG (α := α) : α))) ++ " ]\nMax-min (Tissot axis a-b) scale error: " ++ ((Gen.bin.proj_cli.monitor.fmt (α := α)) "%.5f" factors.tissot_semimajor) ++ " " ++ ((Gen.bin.proj_cli.monitor.fmt (α := α)) "%.5f" factors.tissot_semiminor) ++ "\n\n")

@[nospecialize] def Gen.bin.proj_cli.monitor.verbose_lines {α : Type} [Num α] (input : (Array Int)) (options : (Gen.bin.proj_cli.Options α)) (job : (Gen.bin.proj_cli.Job α)) (out : (Array Int)) (errors : (Array String)) : ((Array Int) × (Array String)) := Id.run do
  let mut out := out
  let mut errors := errors
  let mut pos := (0 : Int)
  for _ in [0:Rs.loopFuel] do
    let (t'1, t'2) := Gen.bin.proj_cli.next_line (α := α) input pos
    pos := t'2
    let some line := t'1
      | break
    let mut line := line
    if (line.back?) ≠ (some (10 : Int)) then
      line := line.push (10 : Int)
    if (Rs.getO line 0) = (some (Gen.bin.proj_cli.Options.tag' (α := α) options)) then
      out := out ++ line
      continue
    let (inverse, start) := match Rs.getO line 0 with | some 73 | some 105 => (true, (1 : Int)) | _ => (options.inverse, (0 : Int))
    let reader := if inverse = true then (Gen.dms.strtod (α := α)) else (Gen.bin.dms.dmstor (α := α))
    let (first, second, rest) := (Gen.bin.proj_cli.monitor.read_pair (α := α)) (Rs.slice line start (Int.ofNat line.size)) reader
    let (u, v) := if options.reversal.input = true then (second, first) else (first, second)
    let point := if inverse = true then (let (x, y) := match options.prescale with | some factor => (u * factor, v * factor) | none => (u, v); Except.map (fun ((lam, phi) : (α × α)) => (lam, phi, x, y)) (Gen.bin.proj_cli.Job.unproject (α := α) job x y)) else (Except.map (fun ((x, y) : (α × α)) => (let (x'3, y'4) := match options.postscale with | some factor => (x * factor, y * factor) | none => (x, y); (u, v, x'3, y'4))) (Gen.bin.proj_cli.Job.project (α := α) job u v))
    let .ok (lam, phi, x, y) := point
      | errors := errors.push "point cannot be projected"
        continue
    let some block := (Gen.bin.proj_cli.monitor.block (α := α)) lam phi x y job options
      | errors := errors.push "failed to compute factors"
        continue
    if rest ≠ #[(10 : Int)] then
      out := out ++ rest
    out := out ++ (Rs.bytes block)
  return (out, errors)

end ProjModel
