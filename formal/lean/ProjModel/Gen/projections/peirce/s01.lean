-- Written by formal/extract from src/projections/peirce.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.engine.s00
import ProjModel.Gen.projections.peirce.s00

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.projections.peirce.PeirceQ.forward {α : Type} [Num α] (self : (Gen.projections.peirce.PeirceQ α)) (lam : α) (phi : α) : (Except Gen.engine.TransformError (α × α)) := do
  if ((Gen.projections.peirce.hemisphere_rejected (α := α)) self.shape phi) = true then
    throw Gen.engine.TransformError.OutsideDomain
  let (x, y, outside) := Gen.projections.peirce.PeirceQ.project (α := α) self lam phi
  if outside = true then
    throw Gen.engine.TransformError.OutsideDomain
  else
    return (x, y)

@[nospecialize] def Gen.projections.peirce.generic_inverse {α : Type} [Num α] (x : α) (y : α) (lam : α) (phi : α) (tolerance : α) (forward : (α → α → (α × α))) : (Except Gen.engine.TransformError (α × α)) := do
  let mut lam := lam
  let mut phi := phi
  let mut forward := forward
  let mut dlam_x := (0.0 : α)
  let mut dlam_y := (0.0 : α)
  let mut dphi_x := (0.0 : α)
  let mut dphi_y := (0.0 : α)
  for i in Rs.rangeI (0 : Int) (15 : Int) do
    let (approx_x, approx_y) := forward lam phi
    let dx := approx_x - x
    let dy := approx_y - y
    if ((Num.abs dx) < tolerance) ∧ ((Num.abs dy) < tolerance) then
      return (lam, phi)
    if ((i = (0 : Int)) ∨ ((Num.abs dx) > (1.0e-6 : α))) ∨ ((Num.abs dy) > (1.0e-6 : α)) then
      let step_lam := if lam > (0.0 : α) then (-1.0e-6 : α) else (1.0e-6 : α)
      let (x_lam, y_lam) := forward (lam + step_lam) phi
      let dx_lam := (x_lam - approx_x) / step_lam
      let dy_lam := (y_lam - approx_y) / step_lam
      let step_phi := if phi > (0.0 : α) then (-1.0e-6 : α) else (1.0e-6 : α)
      let (x_phi, y_phi) := forward lam (phi + step_phi)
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

@[nospecialize] def Gen.projections.peirce.PeirceQ.inverse {α : Type} [Num α] (self : (Gen.projections.peirce.PeirceQ α)) (x : α) (y : α) : (Except Gen.engine.TransformError (α × α)) := do
  let mut t'1 : (α × α) := default
  match self.shape with
  | Gen.projections.peirce.Shape.Square =>
    match (Gen.projections.peirce.square_start (α := α)) x y with
    | Gen.projections.peirce.Start.Exact lam phi =>
      return (lam, phi)
    | Gen.projections.peirce.Start.Guess lam phi =>
      t'1 := (lam, phi)
  | Gen.projections.peirce.Shape.Diamond =>
    match (Gen.projections.peirce.diamond_start (α := α)) x y with
    | Gen.projections.peirce.Start.Exact lam phi =>
      return (lam, phi)
    | Gen.projections.peirce.Start.Guess lam phi =>
      t'1 := (lam, phi)
  | Gen.projections.peirce.Shape.North | Gen.projections.peirce.Shape.South | Gen.projections.peirce.Shape.Horizontal | Gen.projections.peirce.Shape.Vertical =>
    throw Gen.engine.TransformError.NoInverse
  let (lam, phi) := t'1
  let search := fun lam'5 phi'6 => (Gen.projections.peirce.generic_inverse (α := α)) x y lam'5 phi'6 (1.0e-10 : α) (fun (lam'7 : α) (phi'8 : α) => (let (px, py, _) := Gen.projections.peirce.PeirceQ.project (α := α) self lam'7 phi'8; (px, py)))
  let mut t'9 : Gen.engine.TransformError := default
  match search lam phi with
  | .ok point =>
    return point
  | .error refused =>
    t'9 := refused
  let refused := t'9
  for phi'10 in #[-(Rs.fracPi4 : α), (Rs.fracPi4 : α)] do
    for step in #[(-3.0 : α), (-2.0 : α), (-1.0 : α), (0.0 : α), (1.0 : α), (2.0 : α), (3.0 : α), (4.0 : α)] do
      match search (step * (Rs.fracPi4 : α)) phi'10 with
      | .ok point =>
        return point
      | _ =>
        pure ()
  throw refused

@[nospecialize] def Gen.projections.peirce.PeirceQ.toKernel {α : Type} [Num α] (self : (Gen.projections.peirce.PeirceQ α)) : (Gen.engine.Kernel α) :=
  let base : (Gen.engine.Kernel α) := { (default : (Gen.engine.Kernel α)) with forward := Gen.projections.peirce.PeirceQ.forward (α := α) self, inverse := Gen.projections.peirce.PeirceQ.inverse (α := α) self }
  base

@[nospecialize] def Gen.projections.peirce.scroll_shift {α : Type} [Num α] (params : Gen.engine.Params) (key : String) : (Except Gen.engine.CreateError α) := do
  if ¬ ((Gen.engine.Params.flag (α := α) params key) = true) then
    return (0.0 : α)
  let t'1 ← Gen.engine.Params.number (α := α) params key
  let shift := t'1.getD (0.0 : α)
  if (shift > (1.0 : α)) ∨ (shift < (-1.0 : α)) then
    throw (Gen.engine.CreateError.IllegalValue key)
  else
    return shift

end ProjModel
