-- Written by formal/extract from src/projections/sphere2.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.projmath

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

structure Gen.projections.sphere2.Moll (α : Type) where
  c_x : α
  c_y : α
  c_p : α
deriving Inhabited

structure Gen.projections.sphere2.Bacon where
  bacn : Bool
  ortl : Bool
deriving Inhabited, Repr, DecidableEq

structure Gen.projections.sphere2.Gins8 where
deriving Inhabited, Repr, DecidableEq

inductive Gen.projections.sphere2.GnKind (α : Type) where
  | Sphere (m : α) (n : α) (c_x : α) (c_y : α)
  | Ellipsoid (es : α) (meridian : (Gen.projmath.Meridian α))
deriving Inhabited

structure Gen.projections.sphere2.GnSinu (α : Type) where
  kind : (Gen.projections.sphere2.GnKind α)
deriving Inhabited

structure Gen.projections.sphere2.Goode (α : Type) where
  sinu : (Gen.projections.sphere2.GnSinu α)
  moll : (Gen.projections.sphere2.Moll α)
deriving Inhabited

@[nospecialize] def Gen.projections.sphere2.GOODE_LIM {α : Type} [Num α] : α :=
  (0.71093078197902358062 : α)

@[nospecialize] def Gen.projections.sphere2.GOODE_Y {α : Type} [Num α] : α :=
  (0.05280 : α)

structure Gen.projections.sphere2.Hammer (α : Type) where
  w : α
  m : α
  rm : α
deriving Inhabited

structure Gen.projections.sphere2.Hatano where
deriving Inhabited, Repr, DecidableEq

@[nospecialize] def Gen.projections.sphere2.LOXIM_EPS {α : Type} [Num α] : α :=
  (1.0e-8 : α)

structure Gen.projections.sphere2.Loxim (α : Type) where
  phi1 : α
  cosphi1 : α
  tanphi1 : α
deriving Inhabited

structure Gen.projections.sphere2.MbtFps where
deriving Inhabited, Repr, DecidableEq

structure Gen.projections.sphere2.Mbtfpp where
deriving Inhabited, Repr, DecidableEq

structure Gen.projections.sphere2.Mbtfpq where
deriving Inhabited, Repr, DecidableEq

structure Gen.projections.sphere2.NellH where
deriving Inhabited, Repr, DecidableEq

structure Gen.projections.sphere2.Putp3 (α : Type) where
  a : α
deriving Inhabited

@[nospecialize] def Gen.projections.sphere2.PUTP3_C {α : Type} [Num α] : α :=
  (0.79788456 : α)

structure Gen.projections.sphere2.Putp4 (α : Type) where
  c_x : α
  c_y : α
deriving Inhabited

@[nospecialize] def Gen.projections.sphere2.PUTP4_SINE {α : Type} [Num α] : α :=
  (0.8838834764831844 : α)

structure Gen.projections.sphere2.Putp5 (α : Type) where
  a : α
  b : α
deriving Inhabited

@[nospecialize] def Gen.projections.sphere2.PUTP5_C {α : Type} [Num α] : α :=
  (1.01346 : α)

@[nospecialize] def Gen.projections.sphere2.PUTP5_D {α : Type} [Num α] : α :=
  (1.2158542 : α)

structure Gen.projections.sphere2.Putp6 (α : Type) where
  c_x : α
  c_y : α
  a : α
  b : α
  d : α
deriving Inhabited

@[nospecialize] def Gen.projections.sphere2.PUTP6_POLE {α : Type} [Num α] : α :=
  (1.732050807568877 : α)

structure Gen.projections.sphere2.Times where
deriving Inhabited, Repr, DecidableEq

structure Gen.projections.sphere2.Tobmerc (α : Type) where
  k0 : α
deriving Inhabited

@[nospecialize] def Gen.projections.sphere2.URMFPS_CY {α : Type} [Num α] : α :=
  (1.139753528477 : α)

structure Gen.projections.sphere2.Urmfps (α : Type) where
  n : α
  c_y : α
deriving Inhabited

@[nospecialize] def Gen.projections.sphere2.URMFPS_CX {α : Type} [Num α] : α :=
  (0.8773826753 : α)

structure Gen.projections.sphere2.WagnerV (α : Type) where
  moll : (Gen.projections.sphere2.Moll α)
deriving Inhabited

@[nospecialize] def Gen.projections.sphere2.WAGNER_V_LATITUDE {α : Type} [Num α] : α :=
  (0.8855 : α)

structure Gen.projections.sphere2.Wink2 (α : Type) where
  cosphi1 : α
deriving Inhabited

@[nospecialize] def Gen.projections.sphere2.wink2_polar_angle {α : Type} [Num α] (lat : α) : α := Id.run do
  let half := Num.sin ((0.5 : α) * ((Rs.fracPi2 : α) - lat))
  let c := (((2.0 : α) * (Num.pi : α)) * half) * half
  let mut u := Num.cbrt ((6.0 : α) * c)
  for _ in Rs.rangeI (0 : Int) (4 : Int) do
    if Num.eq u (0.0 : α) then
      break
    let s := u * u
    let tail := (1.0 : α) - ((s / (20.0 : α)) * ((1.0 : α) - ((s / (42.0 : α)) * ((1.0 : α) - ((s / (72.0 : α)) * ((1.0 : α) - (s / (110.0 : α))))))))
    let chord := Num.sin ((0.5 : α) * u)
    u := u - (((((u * s) / (6.0 : α)) * tail) - c) / (((2.0 : α) * chord) * chord))
  return (Rs.fracPi2 : α) - ((0.5 : α) * u)

@[nospecialize] def Gen.projections.sphere2.wink2_xy {α : Type} [Num α] (cosphi1 : α) (lam : α) (lat : α) : (α × α) := Id.run do
  let phi := lat
  let y_lin := phi * ((2.0 : α) / (Num.pi : α))
  let k := (Num.pi : α) * (Num.sin phi)
  let mut phi'1 := phi * (1.8 : α)
  let mut guard := (10 : Int)
  for _ in [0:Rs.loopFuel] do
    if ¬ (guard ≠ (0 : Int)) then break
    let v := ((phi'1 + (Num.sin phi'1)) - k) / ((1.0 : α) + (Num.cos phi'1))
    phi'1 := phi'1 - v
    if (Num.abs v) < (1.0e-7 : α) then
      break
    guard := guard - (1 : Int)
  if guard = (0 : Int) then
    let theta := (Gen.projections.sphere2.wink2_polar_angle (α := α)) (Num.abs lat)
    phi'1 := if lat < (0.0 : α) then (-theta) else theta
  else
    phi'1 := phi'1 * (0.5 : α)
  return (((0.5 : α) * lam) * ((Num.cos phi'1) + cosphi1), (Rs.fracPi4 : α) * ((Num.sin phi'1) + y_lin))

@[nospecialize] def Gen.projections.sphere2.gn_sphere {α : Type} [Num α] (m : α) (n : α) : (Gen.projections.sphere2.GnKind α) :=
  (let c_y := Num.sqrt ((m + (1.0 : α)) / n); Gen.projections.sphere2.GnKind.Sphere m n (c_y / (m + (1.0 : α))) c_y)

structure Gen.projections.sphere2.Sts (α : Type) where
  c_x : α
  c_y : α
  c_p : α
  tan_mode : Bool
deriving Inhabited

@[nospecialize] def Gen.projections.sphere2.LAT_1 {α : Type} [Num α] : (Array String) :=
  #["lat_1"]

@[nospecialize] def Gen.projections.sphere2.LAT_PAIR {α : Type} [Num α] : (Array String) :=
  #["lat_1", "lat_2"]

@[nospecialize] def Gen.projections.sphere2.NONE {α : Type} [Num α] : (Array String) :=
  #[]

@[nospecialize] def Gen.projections.sphere2.extra_keys {α : Type} [Num α] (name : String) : (Option (Array String)) := Id.run do
  let mut t'1 : (Array String) := default
  match name with
  | "hammer" =>
    t'1 := #["W", "M"]
  | "wink2" =>
    t'1 := (Gen.projections.sphere2.LAT_1 (α := α) : (Array String))
  | "loxim" =>
    t'1 := (Gen.projections.sphere2.LAT_PAIR (α := α) : (Array String))
  | "gn_sinu" =>
    t'1 := #["m", "n"]
  | "urmfps" =>
    t'1 := #["n"]
  | "kav5" | "qua_aut" | "fouc" | "mbt_s" | "moll" | "wag4" | "wag5" | "tobmerc" | "putp3" | "putp3p" | "putp4p" | "weren" | "putp5" | "putp5p" | "putp6" | "putp6p" | "sinu" | "eck6" | "mbtfps" | "hatano" | "mbt_fps" | "nell_h" | "mbtfpp" | "mbtfpq" | "bacon" | "apian" | "ortel" | "times" | "wag1" | "gins8" | "goode" =>
    t'1 := (Gen.projections.sphere2.NONE (α := α) : (Array String))
  | _ =>
    return none
  return some t'1

end ProjModel
