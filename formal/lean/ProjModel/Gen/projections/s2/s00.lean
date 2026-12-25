-- Written by formal/extract from src/projections/s2.rs. Do not edit.
import ProjModel.World

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

inductive Gen.projections.s2.Uv where
  | Linear
  | Quadratic
  | Tangent
  | None
deriving Inhabited, Repr, DecidableEq
def Gen.projections.s2.Uv.toIdx : Gen.projections.s2.Uv → Int
  | .Linear => 0
  | .Quadratic => 1
  | .Tangent => 2
  | .None => 3

@[nospecialize] def Gen.projections.s2.EPS_LAT {α : Type} [Num α] : α :=
  (1.0e-12 : α)

@[nospecialize] def Gen.projections.s2.geocentric_latitude {α : Type} [Num α] (phi : α) (one_es : α) : α :=
  (let limit := (Rs.fracPi2 : α) - (1.0e-9 : α); if ((Num.abs phi) > limit) ∨ (Num.eq one_es (1.0 : α)) then phi else (Num.atan ((Num.tan phi) / one_es)))

@[nospecialize] def Gen.projections.s2.uv_to_st {α : Type} [Num α] (u : α) (uv : Gen.projections.s2.Uv) : α :=
  match uv with | Gen.projections.s2.Uv.Linear => (0.5 : α) * (u + (1.0 : α)) | Gen.projections.s2.Uv.Quadratic => (if u ≥ (0.0 : α) then ((0.5 : α) * (Num.sqrt ((1.0 : α) + ((3.0 : α) * u)))) else ((1.0 : α) - ((0.5 : α) * (Num.sqrt ((1.0 : α) - ((3.0 : α) * u)))))) | Gen.projections.s2.Uv.Tangent => ((2.0 : α) * (Rs.frac1Pi : α)) * ((Num.atan u) + (Rs.fracPi4 : α)) | Gen.projections.s2.Uv.None => u

@[nospecialize] def Gen.projections.s2.xyz_to_face_uv {α : Type} [Num α] (face : Int) (x : α) (y : α) (z : α) : (α × α) :=
  match face with | 0 => (y / x, z / x) | 1 => ((-x) / y, z / y) | 2 => ((-x) / z, (-y) / z) | 3 => (z / x, y / x) | 4 => (z / y, (-x) / y) | _ => ((-y) / z, (-x) / z)

@[nospecialize] def Gen.projections.s2.face_uv_to_xyz {α : Type} [Num α] (face : Int) (u : α) (v : α) : (α × α × α) :=
  (let major := (1.0 : α) / (Num.sqrt (((1.0 : α) + (u * u)) + (v * v))); let minor_u := u * major; let minor_v := v * major; match face with | 0 => (major, minor_u, minor_v) | 1 => (-minor_u, major, minor_v) | 2 => (-minor_u, -minor_v, major) | 3 => (-major, -minor_v, -minor_u) | 4 => (minor_v, -major, -minor_u) | _ => (minor_v, minor_u, -major))

@[nospecialize] def Gen.projections.s2.TAN_EPS {α : Type} [Num α] : α :=
  (1.0 : α) / (Num.ofInt (Rs.shl (1 : Int) (53 : Int)) : α)

@[nospecialize] def Gen.projections.s2.st_to_uv {α : Type} [Num α] (s : α) (uv : Gen.projections.s2.Uv) : α :=
  match uv with | Gen.projections.s2.Uv.Linear => ((2.0 : α) * s) - (1.0 : α) | Gen.projections.s2.Uv.Quadratic => (if s ≥ (0.5 : α) then (((((4.0 : α) * s) * s) - (1.0 : α)) / (3.0 : α)) else (((1.0 : α) - (((4.0 : α) * ((1.0 : α) - s)) * ((1.0 : α) - s))) / (3.0 : α))) | Gen.projections.s2.Uv.Tangent => (let s'1 := Num.tan (((Rs.fracPi2 : α) * s) - (Rs.fracPi4 : α)); s'1 + ((Gen.projections.s2.TAN_EPS (α := α) : α) * s'1)) | Gen.projections.s2.Uv.None => s

@[nospecialize] def Gen.projections.s2.face_from_origin {α : Type} [Num α] (phi0 : α) (lam0 : α) : Int :=
  (let polar := (Rs.fracPi2 : α) - (Rs.fracPi8 : α); if phi0 ≥ polar then (2 : Int) else (if phi0 ≤ (-polar) then (5 : Int) else (if (Num.abs lam0) ≤ (Rs.fracPi4 : α) then (0 : Int) else (if (Num.abs lam0) ≤ ((Rs.fracPi2 : α) + (Rs.fracPi4 : α)) then (if lam0 > (0.0 : α) then (1 : Int) else (4 : Int)) else (3 : Int)))))

@[nospecialize] def Gen.projections.s2.extra_keys {α : Type} [Num α] (name : String) : (Option (Array String)) :=
  if name = "s2" then (some #["UVtoST"]) else none

end ProjModel
