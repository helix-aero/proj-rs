-- Written by formal/extract from src/bin/support/proj_cli.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.bin.dms
import ProjModel.Gen.bin.proj_cli.s00
import ProjModel.Gen.bin.proj_cli.s01
import ProjModel.Gen.dms
import ProjModel.Gen.engine.s00
import ProjModel.Gen.engine.s02

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

structure Gen.bin.proj_cli.Job (α : Type) where
  operation : (Gen.engine.Operation α)
  degrees_forward : Bool
  degrees_inverse : Bool
  axes : (Gen.bin.proj_cli.CrsAxes α)
deriving Inhabited

@[nospecialize] def Gen.bin.proj_cli.Job.factors {α : Type} [Num α] (self : (Gen.bin.proj_cli.Job α)) (lam : α) (phi : α) : (Except Unit (Array α)) := do
  let t'1 ← Except.mapError (fun (_ : Gen.engine.TransformError) => ()) (Gen.engine.Operation.factors (α := α) self.operation lam phi)
  let f := t'1
  let factors := #[f.meridional_scale, f.parallel_scale, f.areal_scale, Rs.toDegrees f.angular_distortion, f.tissot_semimajor, f.tissot_semiminor]
  if (factors.all (fun (value : α) => Num.isFinite value)) = true then
    return factors
  else
    throw ()

@[nospecialize] def Gen.bin.proj_cli.Job.project {α : Type} [Num α] (self : (Gen.bin.proj_cli.Job α)) (lon : α) (lat : α) : (Except Unit (α × α)) := do
  let mut lat'1 := lat
  if (Num.abs lat'1) > (Rs.fracPi2 : α) then
    if (lat'1 > (0.0 : α)) ∧ ((lat'1 - (Rs.fracPi2 : α)) ≤ (1.0e-12 : α)) then
      lat'1 := (Rs.fracPi2 : α)
    else
      throw ()
  if (Num.abs lon) > (10.0 : α) then
    throw ()
  let coord := ({ x := lon, y := lat'1, z := (0.0 : α), t := (0.0 : α) } : (Gen.engine.Coord α))
  let t'2 ← Except.mapError (fun (_ : Gen.engine.TransformError) => ()) (Gen.engine.Operation.forward (α := α) self.operation coord)
  let got := t'2
  return Gen.bin.proj_cli.CrsAxes.in_crs_axes (α := α) self.axes got.x got.y

@[nospecialize] def Gen.bin.proj_cli.Job.unproject {α : Type} [Num α] (self : (Gen.bin.proj_cli.Job α)) (first : α) (second : α) : (Except Unit (α × α)) := do
  let (x, y) := Gen.bin.proj_cli.CrsAxes.in_east_north (α := α) self.axes first second
  let coord := ({ x := x, y := y, z := (0.0 : α), t := (0.0 : α) } : (Gen.engine.Coord α))
  let t'1 ← Except.mapError (fun (_ : Gen.engine.TransformError) => ()) (Gen.engine.Operation.inverse (α := α) self.operation coord)
  let got := t'1
  return (got.x, got.y)

@[nospecialize] def Gen.bin.proj_cli.measure {α : Type} [Num α] (u : α) (v : α) (options : (Gen.bin.proj_cli.Options α)) (job : (Gen.bin.proj_cli.Job α)) (error_seen : Bool) : ((Gen.bin.proj_cli.Measure α) × Bool) := Id.run do
  let mut error_seen := error_seen
  let (u'1, v'2) := match options.prescale with | some factor => (u * factor, v * factor) | none => (u, v)
  let finite := (Num.isFinite u'1) && (Num.isFinite v'2)
  let mut factors : (Option String) := none
  if options.factors = true then
    let mut t'3 : String := default
    if finite = true then
      let found := Gen.bin.proj_cli.Job.factors (α := α) job u'1 v'2
      error_seen := error_seen || found.toOption.isNone
      let t'4 := found
      match t'4 with
      | .ok values =>
        if (¬ (error_seen = true)) then
          let parts : (Array String) := values.map (fun (value : α) => ((Gen.bin.dms.format_number (α := α)) "%g" value).getD default)
          t'3 := "\t<" ++ (Rs.join parts " ") ++ ">"
        else
          match t'4 with
          | _ =>
            t'3 := "\t<* * * * * *>"
      | _ =>
        match t'4 with
        | _ =>
          t'3 := "\t<* * * * * *>"
    else
      t'3 := "\t<* * * * * *>"
    let text := t'3
    factors := some text
  let value := if finite = true then (let result := if options.inverse = true then (Gen.bin.proj_cli.Job.unproject (α := α) job u'1 v'2) else (Gen.bin.proj_cli.Job.project (α := α) job u'1 v'2); Option.map (fun ((a, b) : (α × α)) => match options.postscale with | some factor => (a * factor, b * factor) | none => (a, b)) result.toOption) else none
  return (({ value := value, factors := factors } : (Gen.bin.proj_cli.Measure α)), error_seen)

@[nospecialize] def Gen.bin.proj_cli.coordinates_text {α : Type} [Num α] (a : α) (b : α) (options : (Gen.bin.proj_cli.Options α)) (job : (Gen.bin.proj_cli.Job α)) : String :=
  if options.inverse = true then (let (lon, lat) := if job.degrees_inverse = true then (a * (Gen.bin.dms.RAD_TO_DEG (α := α) : α), b * (Gen.bin.dms.RAD_TO_DEG (α := α) : α)) else (a, b); match options.oform with | some format => (let first := ((Gen.bin.dms.format_number (α := α)) format lon).getD default; let second := ((Gen.bin.dms.format_number (α := α)) format lat).getD default; if options.reversal.output = true then ((Gen.bin.proj_cli.joined (α := α)) second first) else ((Gen.bin.proj_cli.joined (α := α)) first second)) | _ => (let first := (Gen.bin.dms.rtodms (α := α)) a options.dms (69 : Int) (87 : Int); let second := (Gen.bin.dms.rtodms (α := α)) b options.dms (78 : Int) (83 : Int); if options.reversal.output = true then ((Gen.bin.proj_cli.joined (α := α)) second first) else ((Gen.bin.proj_cli.joined (α := α)) first second))) else (let (east, north) := if job.degrees_forward = true then (a * (Gen.bin.dms.RAD_TO_DEG (α := α) : α), b * (Gen.bin.dms.RAD_TO_DEG (α := α) : α)) else (a, b); let format := options.oform.getD "%.2f"; let first := ((Gen.bin.dms.format_number (α := α)) format east).getD default; let second := ((Gen.bin.dms.format_number (α := α)) format north).getD default; if options.reversal.output = true then ((Gen.bin.proj_cli.joined (α := α)) second first) else ((Gen.bin.proj_cli.joined (α := α)) first second))

@[nospecialize] def Gen.bin.proj_cli.text_out {α : Type} [Num α] (measure : (Gen.bin.proj_cli.Measure α)) (options : (Gen.bin.proj_cli.Options α)) (job : (Gen.bin.proj_cli.Job α)) : String := Id.run do
  let mut text := match measure.value with | some (a, b) => (Gen.bin.proj_cli.coordinates_text (α := α)) a b options job | none => options.error_text
  match measure.factors with
  | some factors =>
    text := text ++ factors
  | _ =>
    pure ()
  return text

@[nospecialize] def Gen.bin.proj_cli.record {α : Type} [Num α] (line : (Array Int)) (options : (Gen.bin.proj_cli.Options α)) (job : (Gen.bin.proj_cli.Job α)) (error_seen : Bool) : ((Array Int) × Bool) := Id.run do
  let mut error_seen := error_seen
  let mut s := (0 : Int)
  let (first, used) := if options.inverse = true then ((Gen.dms.strtod (α := α)) (Rs.slice line s (Int.ofNat line.size))) else ((Gen.bin.dms.dmstor (α := α)) (Rs.slice line s (Int.ofNat line.size)))
  s := s + used
  let (second, used'1) := if options.inverse = true then ((Gen.dms.strtod (α := α)) (Rs.slice line s (Int.ofNat line.size))) else ((Gen.bin.dms.dmstor (α := α)) (Rs.slice line s (Int.ofNat line.size)))
  s := s + used'1
  let (u, v) := if options.reversal.input = true then (second, first) else (first, second)
  let (t'2, t'3) := Gen.bin.proj_cli.measure (α := α) u v options job error_seen
  error_seen := t'3
  let measure := t'2
  if options.binary.output = true then
    return ((Gen.bin.proj_cli.binary_out (α := α)) measure, error_seen)
  let mut out : (Array Int) := #[]
  if options.echo = true then
    out := out ++ (Rs.slice line (0 : Int) s)
    out := out.push (9 : Int)
  out := out ++ (Rs.bytes ((Gen.bin.proj_cli.text_out (α := α)) measure options job))
  out := out ++ (Rs.slice line s (Int.ofNat line.size))
  return (out, error_seen)

end ProjModel
