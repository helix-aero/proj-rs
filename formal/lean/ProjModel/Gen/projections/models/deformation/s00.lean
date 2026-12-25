-- Written by formal/extract from src/projections/models/deformation.rs. Do not edit.
import ProjModel.World

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.projections.models.deformation.enu_to_geocentric {α : Type} [Num α] (lam : α) (phi : α) (east : α) (north : α) (up : α) : (α × α × α) :=
  (let sp := Num.sin phi; let cp := Num.cos phi; let sl := Num.sin lam; let cl := Num.cos lam; (((((-sp) * cl) * north) - (sl * east)) + ((cp * cl) * up), ((((-sp) * sl) * north) + (cl * east)) + ((cp * sl) * up), (cp * north) + (sp * up)))

@[nospecialize] def Gen.projections.models.deformation.REL {α : Type} [Num α] : α :=
  (1.0e-5 : α)

@[nospecialize] def Gen.projections.models.deformation.dim_i {α : Type} [Num α] (value : Int) : α :=
  (Num.ofInt value : α)

@[nospecialize] def Gen.projections.models.deformation.i32_width {α : Type} [Num α] (value : Int) : Int :=
  Rs.wrapI 32 value

@[nospecialize] def Gen.projections.models.deformation.trunc_i32 {α : Type} [Num α] (value : α) : Int :=
  Rs.satInt (-(2 ^ 31)) (2 ^ 31 - 1) value

@[nospecialize] def Gen.projections.models.deformation.dim {α : Type} [Num α] (value : Int) : α :=
  (Num.ofInt value : α)

@[nospecialize] def Gen.projections.models.deformation.nodata {α : Type} [Num α] (value : α) : Bool :=
  ((decide (value > (1000.0 : α))) || (decide (value < (-1000.0 : α)))) || (decide (Num.eq value (-88.88880 : α)))

@[nospecialize] def Gen.projections.models.deformation.TOL {α : Type} [Num α] : α :=
  (1.0e-8 : α)

@[nospecialize] def Gen.projections.models.deformation.keys {α : Type} [Num α] : (Array String) :=
  #["dt", "t_epoch", "t_obs", "grids", "xy_grids", "z_grids"]

end ProjModel
