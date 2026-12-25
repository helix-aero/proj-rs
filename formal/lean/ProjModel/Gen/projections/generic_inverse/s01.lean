-- Written by formal/extract from src/projections/generic_inverse.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.engine.s00

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.projections.generic_inverse.generic_inverse_2d {α : Type} [Num α] (x : α) (y : α) (lam : α) (phi : α) (tolerance : α) (forward : (α → α → (Except Gen.engine.TransformError (α × α)))) : (Except Gen.engine.TransformError (α × α)) := do
  let mut lam := lam
  let mut phi := phi
  let mut forward := forward
  let mut dlam_x := (0.0 : α)
  let mut dlam_y := (0.0 : α)
  let mut dphi_x := (0.0 : α)
  let mut dphi_y := (0.0 : α)
  for i in Rs.rangeI (0 : Int) (15 : Int) do
    let t'1 ← forward lam phi
    let (approx_x, approx_y) := t'1
    let dx := approx_x - x
    let dy := approx_y - y
    if ((Num.abs dx) < tolerance) ∧ ((Num.abs dy) < tolerance) then
      return (lam, phi)
    if ((i = (0 : Int)) ∨ ((Num.abs dx) > (1.0e-6 : α))) ∨ ((Num.abs dy) > (1.0e-6 : α)) then
      let step_lam := if lam > (0.0 : α) then (-1.0e-6 : α) else (1.0e-6 : α)
      let t'2 ← forward (lam + step_lam) phi
      let (x_lam, y_lam) := t'2
      let dx_lam := (x_lam - approx_x) / step_lam
      let dy_lam := (y_lam - approx_y) / step_lam
      let step_phi := if phi > (0.0 : α) then (-1.0e-6 : α) else (1.0e-6 : α)
      let t'3 ← forward lam (phi + step_phi)
      let (x_phi, y_phi) := t'3
      let dx_phi := (x_phi - approx_x) / step_phi
      let dy_phi := (y_phi - approx_y) / step_phi
      let det := (dx_lam * dy_phi) - (dx_phi * dy_lam)
      if ¬ Num.eq det (0.0 : α) then
        dlam_x := dy_phi / det
        dlam_y := (-dx_phi) / det
        dphi_x := (-dy_lam) / det
        dphi_y := dx_lam / det
    lam := lam - (Rs.clampF ((dx * dlam_x) + (dy * dlam_y)) (-0.3 : α) (0.3 : α))
    lam := Rs.clampF lam (-(Num.pi : α)) (Num.pi : α)
    phi := phi - (Rs.clampF ((dx * dphi_x) + (dy * dphi_y)) (-0.3 : α) (0.3 : α))
    phi := Rs.clampF phi (-(Rs.fracPi2 : α)) (Rs.fracPi2 : α)
  throw Gen.engine.TransformError.OutsideDomain

end ProjModel
