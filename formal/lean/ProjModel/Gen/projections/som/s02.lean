-- Written by formal/extract from src/projections/som.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.engine.s00
import ProjModel.Gen.engine.s01
import ProjModel.Gen.projections.som.s00
import ProjModel.Gen.projections.som.s01

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.projections.som.Som.toKernel {α : Type} [Num α] (self : (Gen.projections.som.Som α)) : (Gen.engine.Kernel α) :=
  let base : (Gen.engine.Kernel α) := { (default : (Gen.engine.Kernel α)) with forward := Gen.projections.som.Som.forward (α := α) self, inverse := Gen.projections.som.Som.inverse (α := α) self }
  { base with gpu_kernel := Gen.engine.Kernel.gpu_kernel' (α := α) base }

@[nospecialize] def Gen.projections.som.build {α : Type} [Num α] (name : String) (params : Gen.engine.Params) (frame : (Gen.engine.Frame α)) : (Except Gen.engine.CreateError (Option (Gen.engine.Step α))) := do
  let mut t'1 : (α × α × α × α) := default
  match name with
  | "som" =>
    let t'3 ← Gen.engine.Params.radians (α := α) params "asc_lon"
    let asc := t'3.getD (0.0 : α)
    let t'4 ← Gen.engine.Params.radians (α := α) params "inc_angle"
    let alf := t'4.getD (0.0 : α)
    let t'5 ← Gen.engine.Params.number (α := α) params "ps_rev"
    let p22 := t'5.getD (0.0 : α)
    let t'6 ← (Gen.projections.som.require_range (α := α)) asc (-(Gen.projections.som.TWOPI (α := α) : α)) (Gen.projections.som.TWOPI (α := α) : α) "asc_lon"
    let t'7 ← (Gen.projections.som.require_range (α := α)) alf (0.0 : α) (Num.pi : α) "inc_angle"
    if p22 < (0.0 : α) then
      throw (Gen.engine.CreateError.IllegalValue "ps_rev")
    t'1 := (asc, alf, p22, (0.0 : α))
  | "misrsom" =>
    let t'9 ← Gen.engine.Params.integer (α := α) params "path"
    let path := t'9.getD (0 : Int)
    if ¬ ((decide ((1 : Int) ≤ path) && decide (path ≤ (233 : Int))) = true) then
      throw (Gen.engine.CreateError.IllegalValue "path")
    let path'10 := (Num.ofInt path : α)
    t'1 := (((Gen.projections.som.DEG (α := α) : α) * (129.3056 : α)) - (((Gen.projections.som.TWOPI (α := α) : α) / (233.0 : α)) * path'10), (98.30382 : α) * (Gen.projections.som.DEG (α := α) : α), (98.88 : α) / (1440.0 : α), (0.0 : α))
  | "lsat" =>
    let t'12 ← Gen.engine.Params.integer (α := α) params "lsat"
    let land := t'12.getD (0 : Int)
    if ¬ ((decide ((1 : Int) ≤ land) && decide (land ≤ (5 : Int))) = true) then
      throw (Gen.engine.CreateError.IllegalValue "lsat")
    let max_path := if land ≤ (3 : Int) then (251 : Int) else (233 : Int)
    let t'13 ← Gen.engine.Params.integer (α := α) params "path"
    let path := t'13.getD (0 : Int)
    if (path ≤ (0 : Int)) ∨ (path > max_path) then
      throw (Gen.engine.CreateError.IllegalValue "path")
    let path'14 := (Num.ofInt path : α)
    let rlm := (Num.pi : α) * (((1.0 : α) / (248.0 : α)) + (0.5161290322580645 : α))
    if land ≤ (3 : Int) then
      t'1 := (((Gen.projections.som.DEG (α := α) : α) * (128.87 : α)) - (((Gen.projections.som.TWOPI (α := α) : α) / (251.0 : α)) * path'14), (Gen.projections.som.DEG (α := α) : α) * (99.092 : α), (103.2669323 : α) / (1440.0 : α), rlm)
    else
      t'1 := (((Gen.projections.som.DEG (α := α) : α) * (129.3 : α)) - (((Gen.projections.som.TWOPI (α := α) : α) / (233.0 : α)) * path'14), (Gen.projections.som.DEG (α := α) : α) * (98.2 : α), (98.8841202 : α) / (1440.0 : α), rlm)
  | _ =>
    return none
  let (asc, alf, p22, rlm) := t'1
  let placed := ({ frame with lam0 := asc } : (Gen.engine.Frame α))
  return some ((Gen.engine.classic_step (α := α)) placed (Gen.projections.som.Som.toKernel (α := α) ((Gen.projections.som.Som.new (α := α)) alf p22 rlm frame)))

end ProjModel
