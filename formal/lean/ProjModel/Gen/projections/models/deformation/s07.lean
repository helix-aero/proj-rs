-- Written by formal/extract from src/projections/models/deformation.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.ellipsoid
import ProjModel.Gen.engine.s00
import ProjModel.Gen.projections.gridshift.public'.s06
import ProjModel.Gen.projections.models.grid.s00

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

inductive Gen.projections.models.deformation.Grids (α : Type) where
  | Generic (f0 : (Array (Gen.projections.gridshift.public'.GenericShiftGridSet α)))
  | Split (horizontal : (Array (Gen.projections.models.grid.Grid α))) (vertical : (Array (Gen.projections.models.grid.Grid α)))
deriving Inhabited

structure Gen.projections.models.deformation.Deformation (α : Type) where
  grids : (Gen.projections.models.deformation.Grids α)
  dt : (Option α)
  t_epoch : (Option α)
  earth : (Gen.ellipsoid.Ellipsoid α)
deriving Inhabited

@[nospecialize] def Gen.projections.models.deformation.Deformation.distance_ellipsoid {α : Type} [Num α] (self : (Gen.projections.models.deformation.Deformation α)) : (α × α) :=
  (Gen.ellipsoid.Ellipsoid.a' (α := α) self.earth, Gen.ellipsoid.Ellipsoid.es' (α := α) self.earth)

@[nospecialize] def Gen.projections.models.deformation.Deformation.delta_t {α : Type} [Num α] (self : (Gen.projections.models.deformation.Deformation α)) (time : α) : (Except Gen.engine.TransformError α) :=
  match self.dt with | some dt => .ok dt | _ => (if ¬ ((Num.isFinite time) = true) then (.error Gen.engine.TransformError.MissingTime) else (.ok (time - (self.t_epoch.getD (0.0 : α)))))

@[nospecialize] def Gen.projections.models.deformation.Deformation.input_kind {α : Type} [Num α] (self : (Gen.projections.models.deformation.Deformation α)) : Gen.engine.IoKind :=
  Gen.engine.IoKind.Cartesian

@[nospecialize] def Gen.projections.models.deformation.Deformation.output_kind {α : Type} [Num α] (self : (Gen.projections.models.deformation.Deformation α)) : Gen.engine.IoKind :=
  Gen.engine.IoKind.Cartesian

end ProjModel
