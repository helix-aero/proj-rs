-- Written by formal/extract from src/projections/tmerczoned.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.coord
import ProjModel.Gen.ellipsoid
import ProjModel.Gen.engine.s00
import ProjModel.Gen.engine.s01
import ProjModel.Gen.error
import ProjModel.Gen.projections.tmerczoned.s01
import ProjModel.Gen.tmerc.s00

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.projections.tmerczoned.Zoned.toKernel {α : Type} [Num α] (self : (Gen.projections.tmerczoned.Zoned α)) : (Gen.engine.Kernel α) :=
  let base : (Gen.engine.Kernel α) := { (default : (Gen.engine.Kernel α)) with forward := Gen.projections.tmerczoned.Zoned.forward (α := α) self, inverse := Gen.projections.tmerczoned.Zoned.inverse (α := α) self }
  { base with gpu_kernel := Gen.engine.Kernel.gpu_kernel' (α := α) base }

@[nospecialize] def Gen.projections.tmerczoned.build_zoned {α : Type} [Num α] (params : Gen.engine.Params) (frame : (Gen.engine.Frame α)) : (Except Gen.engine.CreateError (Gen.engine.Step α)) := do
  let t'1 ← Gen.engine.Params.radians (α := α) params "width"
  let some zone_width := t'1
    | throw (Gen.engine.CreateError.MissingArgument "width")
  if ¬ (((Num.isFinite zone_width) = true) ∧ (zone_width > (0.0 : α))) then
    throw (Gen.engine.CreateError.IllegalValue "width")
  let t'2 ← Except.mapError (fun (error : Gen.error.ProjectionError) => match error with | Gen.error.ProjectionError.InvalidScale => Gen.engine.CreateError.IllegalValue "k_0" | Gen.error.ProjectionError.NonFinite => Gen.engine.CreateError.IllegalValue "a" | _ => Gen.engine.CreateError.IllegalValue "parameter") ((Gen.tmerc.Tmerc.try_new (α := α)) frame.earth (0.0 : α) (0.0 : α) frame.k0 (0.0 : α) (0.0 : α))
  let tmerc := t'2
  let offset := (1000000.0 : α) * (Gen.ellipsoid.Ellipsoid.ra' (α := α) frame.earth)
  let half_width := (Option.map (fun (edge : (Gen.coord.Projected α)) => edge.east * (Gen.ellipsoid.Ellipsoid.ra' (α := α) frame.earth)) (Gen.tmerc.Tmerc.forward_rad (α := α) tmerc ((0.5 : α) * zone_width) (0.0 : α)).toOption).getD (Num.infinity : α)
  return (Gen.engine.classic_step (α := α)) frame (Gen.projections.tmerczoned.Zoned.toKernel (α := α) ({ tmerc := tmerc, zone_width := zone_width, offset := offset, ra := Gen.ellipsoid.Ellipsoid.ra' (α := α) frame.earth, overlap := decide (half_width ≥ ((0.5 : α) * offset)) } : (Gen.projections.tmerczoned.Zoned α)))

@[nospecialize] def Gen.projections.tmerczoned.build {α : Type} [Num α] (name : String) (params : Gen.engine.Params) (frame : (Gen.engine.Frame α)) : (Except Gen.engine.CreateError (Option (Gen.engine.Step α))) := do
  if name ≠ "tmerczoned" then
    return none
  let t'1 ← (Gen.projections.tmerczoned.build_zoned (α := α)) params frame
  return some t'1

end ProjModel
