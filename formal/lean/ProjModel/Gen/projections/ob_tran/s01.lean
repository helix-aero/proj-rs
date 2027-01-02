-- Written by formal/extract from src/projections/ob_tran.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.engine.s00
import ProjModel.Gen.projections.ob_tran.s00

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.projections.ob_tran.asin_checked {α : Type} [Num α] (value : α) : (Except Gen.engine.TransformError α) := do
  let magnitude := Num.abs value
  if magnitude ≥ (1.0 : α) then
    if magnitude > (Gen.projections.ob_tran.ONE_TOL (α := α) : α) then
      throw Gen.engine.TransformError.OutsideDomain
    return if value < (0.0 : α) then (-(Rs.fracPi2 : α)) else (Rs.fracPi2 : α)
  return Num.asin value

@[nospecialize] def Gen.projections.ob_tran.Same.unit_forward {α : Type} [Num α] (self : Gen.projections.ob_tran.Same) (lam : α) (phi : α) : (Except Gen.engine.TransformError (α × α)) :=
  .ok (lam, phi)

@[nospecialize] def Gen.projections.ob_tran.Same.unit_inverse {α : Type} [Num α] (self : Gen.projections.ob_tran.Same) (x : α) (y : α) : (Except Gen.engine.TransformError (α × α)) :=
  .ok (x, y)

@[nospecialize] def Gen.projections.ob_tran.Same.toUnitForward {α : Type} [Num α] (self : Gen.projections.ob_tran.Same) : (Gen.engine.UnitForward α) :=
  let base : (Gen.engine.UnitForward α) := { (default : (Gen.engine.UnitForward α)) with lam0 := Gen.projections.ob_tran.Same.lam0 (α := α) self, unit_forward := Gen.projections.ob_tran.Same.unit_forward (α := α) self, unit_inverse := Gen.projections.ob_tran.Same.unit_inverse (α := α) self }
  base

@[nospecialize] def Gen.projections.ob_tran.child_definition {α : Type} [Num α] (target : String) (params : Gen.engine.Params) : String := Id.run do
  let mut parts := #["proj=" ++ target]
  for (key, value) in Gen.engine.Params.entries (α := α) params do
    if (match key with | "proj" | "break_cs2cs_recursion" | "o_proj" | "o_lat_p" | "o_lon_p" | "o_alpha" | "o_lon_c" | "o_lat_c" | "o_lon_1" | "o_lat_1" | "o_lon_2" | "o_lat_2" | "inv" | "axis" | "datum" | "geoc" | "towgs84" | "nadgrids" | "geoidgrids" => true | _ => false) = true then
      continue
    match value with
    | some text =>
      parts := parts.push (key ++ "=" ++ text)
    | none =>
      parts := parts.push key
  return Rs.join parts " "

@[nospecialize] def Gen.projections.ob_tran.asin_clamped {α : Type} [Num α] (value : α) : (Except Gen.engine.CreateError α) :=
  Except.mapError (fun (_ : Gen.engine.TransformError) => Gen.engine.CreateError.IllegalValue "o_alpha") ((Gen.projections.ob_tran.asin_checked (α := α)) value)

@[nospecialize] def Gen.projections.ob_tran.pole {α : Type} [Num α] (params : Gen.engine.Params) : (Except Gen.engine.CreateError (α × α)) := do
  if (Gen.engine.Params.flag (α := α) params "o_alpha") = true then
    let t'1 ← Gen.engine.Params.radians (α := α) params "o_lon_c"
    let lamc := t'1.getD (0.0 : α)
    let t'2 ← Gen.engine.Params.radians (α := α) params "o_lat_c"
    let phic := t'2.getD (0.0 : α)
    let t'3 ← Gen.engine.Params.radians (α := α) params "o_alpha"
    let alpha := t'3.getD (0.0 : α)
    if (Num.abs ((Num.abs phic) - (Rs.fracPi2 : α))) ≤ (Gen.projections.ob_tran.TOL (α := α) : α) then
      throw (Gen.engine.CreateError.IllegalValue "o_lat_c")
    let lamp := lamc + ((Gen.projections.ob_tran.atan2_small (α := α)) (-(Num.cos alpha)) ((-(Num.sin alpha)) * (Num.sin phic)))
    let t'4 ← (Gen.projections.ob_tran.asin_clamped (α := α)) (Rs.clampF ((Num.cos phic) * (Num.sin alpha)) (-1.0 : α) (1.0 : α))
    let pole := t'4
    return (lamp, pole)
  if (Gen.engine.Params.flag (α := α) params "o_lat_p") = true then
    let t'5 ← Gen.engine.Params.radians (α := α) params "o_lon_p"
    let lamp := t'5.getD (0.0 : α)
    let t'6 ← Gen.engine.Params.radians (α := α) params "o_lat_p"
    let pole := t'6.getD (0.0 : α)
    return (lamp, pole)
  let t'7 ← Gen.engine.Params.radians (α := α) params "o_lon_1"
  let lam1 := t'7.getD (0.0 : α)
  let t'8 ← Gen.engine.Params.radians (α := α) params "o_lat_1"
  let phi1 := t'8.getD (0.0 : α)
  let t'9 ← Gen.engine.Params.radians (α := α) params "o_lon_2"
  let lam2 := t'9.getD (0.0 : α)
  let t'10 ← Gen.engine.Params.radians (α := α) params "o_lat_2"
  let phi2 := t'10.getD (0.0 : α)
  if (Num.abs phi1) > ((Rs.fracPi2 : α) - (Gen.projections.ob_tran.TOL (α := α) : α)) then
    throw (Gen.engine.CreateError.IllegalValue "o_lat_1")
  if (Num.abs phi2) > ((Rs.fracPi2 : α) - (Gen.projections.ob_tran.TOL (α := α) : α)) then
    throw (Gen.engine.CreateError.IllegalValue "o_lat_2")
  if ((Num.abs (phi1 - phi2)) < (Gen.projections.ob_tran.TOL (α := α) : α)) ∨ ((Num.abs phi1) < (Gen.projections.ob_tran.TOL (α := α) : α)) then
    throw (Gen.engine.CreateError.IllegalValue "o_lat_1")
  let lamp := Num.atan2 ((((Num.cos phi1) * (Num.sin phi2)) * (Num.cos lam1)) - (((Num.sin phi1) * (Num.cos phi2)) * (Num.cos lam2))) ((((Num.sin phi1) * (Num.cos phi2)) * (Num.sin lam2)) - (((Num.cos phi1) * (Num.sin phi2)) * (Num.sin lam1)))
  let pole := Num.atan ((-(Num.cos (lamp - lam1))) / (Num.tan phi1))
  return (lamp, pole)

end ProjModel
