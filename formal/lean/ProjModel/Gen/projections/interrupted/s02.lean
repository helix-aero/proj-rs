-- Written by formal/extract from src/projections/interrupted.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.engine.s00
import ProjModel.Gen.engine.s01
import ProjModel.Gen.projections.interrupted.s00
import ProjModel.Gen.projections.interrupted.s01

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

structure Gen.projections.interrupted.Interrupted (α : Type) where
  base : (Gen.engine.Step α)
  a : α
  ra : α
  lam_borders : (Array α)
  lam_centers : (Array α)
  x_borders : (Array α)
  x_centers : (Array α)
deriving Inhabited

@[nospecialize] def Gen.projections.interrupted.Interrupted.forward {α : Type} [Num α] (self : (Gen.projections.interrupted.Interrupted α)) (lam : α) (phi : α) : (Except Gen.engine.TransformError (α × α)) := do
  let mut center_lam := (0.0 : α)
  let mut center_x := (0.0 : α)
  match (Gen.projections.interrupted.gore_index (α := α)) self.lam_borders lam with
  | some index =>
    center_lam := Rs.idx self.lam_centers index
    center_x := Rs.idx self.x_centers index
  | _ =>
    pure ()
  let t'1 ← self.base.forward ((Gen.engine.Coord.xy (α := α)) (lam - center_lam) phi)
  let projected := t'1
  return ((projected.x * self.ra) + center_x, projected.y * self.ra)

@[nospecialize] def Gen.projections.interrupted.Interrupted.inverse {α : Type} [Num α] (self : (Gen.projections.interrupted.Interrupted α)) (x : α) (y : α) : (Except Gen.engine.TransformError (α × α)) := do
  let mut center_lam := (0.0 : α)
  let mut center_x := (0.0 : α)
  let mut start_lam := (0.0 : α)
  let mut end_lam := (0.0 : α)
  match (Gen.projections.interrupted.gore_index (α := α)) self.x_borders x with
  | some index =>
    center_lam := Rs.idx self.lam_centers index
    center_x := Rs.idx self.x_centers index
    let last := decide ((index + (1 : Int)) = (Int.ofNat self.x_borders.size))
    end_lam := if last = true then (Num.pi : α) else (Rs.idx self.lam_borders index)
    start_lam := if index = (0 : Int) then (-(Num.pi : α)) else (Rs.idx self.lam_borders (index - (1 : Int)))
  | _ =>
    pure ()
  let t'1 ← self.base.inverse ((Gen.engine.Coord.xy (α := α)) ((x - center_x) * self.a) (y * self.a))
  let geographic := t'1
  let lam := geographic.x + center_lam
  if (lam > end_lam) ∨ (lam < start_lam) then
    throw Gen.engine.TransformError.OutsideDomain
  return (lam, geographic.y)

@[nospecialize] def Gen.projections.interrupted.Interrupted.toKernel {α : Type} [Num α] (self : (Gen.projections.interrupted.Interrupted α)) : (Gen.engine.Kernel α) :=
  let base : (Gen.engine.Kernel α) := { (default : (Gen.engine.Kernel α)) with forward := Gen.projections.interrupted.Interrupted.forward (α := α) self, inverse := Gen.projections.interrupted.Interrupted.inverse (α := α) self }
  { base with gpu_kernel := Gen.engine.Kernel.gpu_kernel' (α := α) base }

@[nospecialize] def Gen.projections.interrupted.ExactTmerc.toStep {α : Type} [Num α] (self : (Gen.projections.interrupted.ExactTmerc α)) : (Gen.engine.Step α) :=
  let base : (Gen.engine.Step α) := { (default : (Gen.engine.Step α)) with forward := Gen.projections.interrupted.ExactTmerc.forward (α := α) self, inverse := Gen.projections.interrupted.ExactTmerc.inverse (α := α) self, input_kind := Gen.projections.interrupted.ExactTmerc.input_kind (α := α) self, output_kind := Gen.projections.interrupted.ExactTmerc.output_kind (α := α) self, distance_ellipsoid := Gen.projections.interrupted.ExactTmerc.distance_ellipsoid (α := α) self }
  { base with angular_input_forward := Gen.engine.Step.angular_input_forward' (α := α) base, angular_output_forward := Gen.engine.Step.angular_output_forward' (α := α) base, degree_input_forward := Gen.engine.Step.degree_input_forward' (α := α) base, degree_output_forward := Gen.engine.Step.degree_output_forward' (α := α) base, pipeline_failure := Gen.engine.Step.pipeline_failure' (α := α) base, output_to_metre := Gen.engine.Step.output_to_metre' (α := α) base, unit_projection := Gen.engine.Step.unit_projection' (α := α) base, computes_height := Gen.engine.Step.computes_height' (α := α) base, needs_pipeline_stack := Gen.engine.Step.needs_pipeline_stack' (α := α) base, affine := Gen.engine.Step.affine' (α := α) base, stack_op := Gen.engine.Step.stack_op' (α := α) base, lower_gpu := Gen.engine.Step.lower_gpu' (α := α) base, forward_in_pipeline := Gen.engine.Step.forward_in_pipeline' (α := α) base, inverse_in_pipeline := Gen.engine.Step.inverse_in_pipeline' (α := α) base, forward_batch := Gen.engine.Step.forward_batch' (α := α) base, inverse_batch := Gen.engine.Step.inverse_batch' (α := α) base }

@[nospecialize] def Gen.projections.interrupted.layout {α : Type} [Num α] (base : (Gen.engine.Step α)) (sizes : (Array α)) (ra : α) : (Except Gen.engine.CreateError (Gen.projections.interrupted.Layout α)) := do
  let total := Rs.sumF sizes
  if (Num.eq total (0.0 : α)) ∨ (¬ ((Num.isFinite total) = true)) then
    throw (Gen.engine.CreateError.IllegalValue "gores")
  let mut lam_start := -(Num.pi : α)
  let mut x_semis : (Array α) := #[]
  let mut lam_centers : (Array α) := #[]
  let mut lam_borders : (Array α) := #[]
  for size in sizes do
    let lam_semi := (size * (Num.pi : α)) / total
    let t'1 ← Except.mapError (fun (_ : Gen.engine.TransformError) => Gen.engine.CreateError.IllegalValue "gores") (base.forward ((Gen.engine.Coord.xy (α := α)) lam_semi (0.0 : α)))
    let width := t'1
    if ¬ ((Num.isFinite width.x) = true) then
      throw (Gen.engine.CreateError.IllegalValue "gores")
    x_semis := x_semis.push (width.x * ra)
    lam_centers := lam_centers.push (lam_start + lam_semi)
    let lam_end := lam_start + (lam_semi * (2.0 : α))
    lam_borders := lam_borders.push lam_end
    lam_start := lam_end
  let mut x_start := -(Rs.sumF x_semis)
  let mut x_centers : (Array α) := #[]
  let mut x_borders : (Array α) := #[]
  for width in x_semis do
    x_centers := x_centers.push (x_start + width)
    let x_end := x_start + (width * (2.0 : α))
    x_borders := x_borders.push x_end
    x_start := x_end
  let t'3 := Int.ofNat lam_borders.size - 1
  if 0 ≤ t'3 ∧ t'3 < Int.ofNat lam_borders.size then
    let t'6 := t'3
    lam_borders := Rs.setIdx lam_borders t'6 ((Rs.idx lam_borders t'6) + (1.0 : α))
  let t'8 := Int.ofNat x_borders.size - 1
  if 0 ≤ t'8 ∧ t'8 < Int.ofNat x_borders.size then
    let t'11 := t'8
    x_borders := Rs.setIdx x_borders t'11 ((Rs.idx x_borders t'11) + (100.0 : α))
  return ({ lam_borders := lam_borders, lam_centers := lam_centers, x_borders := x_borders, x_centers := x_centers } : (Gen.projections.interrupted.Layout α))

end ProjModel
