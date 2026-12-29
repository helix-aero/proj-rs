-- Written by formal/extract from src/projections/gridshift/mod.rs. Do not edit.
import ProjModel.World

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

inductive Gen.projections.gridshift.Fail where
  | Missing
  | Invalid
deriving Inhabited, Repr, DecidableEq
def Gen.projections.gridshift.Fail.toIdx : Gen.projections.gridshift.Fail → Int
  | .Missing => 0
  | .Invalid => 1

structure Gen.projections.gridshift.Extent (α : Type) where
  geographic : Bool
  west : α
  south : α
  east : α
  north : α
  res_x : α
  res_y : α
  inv_x : α
  inv_y : α
deriving Inhabited

structure Gen.projections.gridshift.HorizSpec (α : Type) where
  lat : Int
  lon : Int
  to_radian : α
  positive_east : Bool
deriving Inhabited

inductive Gen.projections.gridshift.Domain where
  | Geographic
  | Projected
deriving Inhabited, Repr, DecidableEq
def Gen.projections.gridshift.Domain.toIdx : Gen.projections.gridshift.Domain → Int
  | .Geographic => 0
  | .Projected => 1

structure Gen.projections.gridshift.GridMix where
  geog3d : Bool
  horizontal : Bool
deriving Inhabited, Repr, DecidableEq

inductive Gen.projections.gridshift.Height where
  | Keep
  | Skip
deriving Inhabited, Repr, DecidableEq
def Gen.projections.gridshift.Height.toIdx : Gen.projections.gridshift.Height → Int
  | .Keep => 0
  | .Skip => 1

inductive Gen.projections.gridshift.Interp where
  | FromGrid
  | Bilinear
  | Biquadratic
deriving Inhabited, Repr, DecidableEq
def Gen.projections.gridshift.Interp.toIdx : Gen.projections.gridshift.Interp → Int
  | .FromGrid => 0
  | .Bilinear => 1
  | .Biquadratic => 2

structure Gen.projections.gridshift.Model (α : Type) where
  main : String
  aux : String
  mix : Gen.projections.gridshift.GridMix
  offset_x : α
  offset_y : α
  interpolation : Gen.projections.gridshift.Interp
  height : Gen.projections.gridshift.Height
  space : Gen.projections.gridshift.Domain
deriving Inhabited

@[nospecialize] def Gen.projections.gridshift.MAX_ITER {α : Type} [Num α] : Int :=
  (10 : Int)

inductive Gen.projections.gridshift.Pass where
  | Full
  | Vertical
deriving Inhabited, Repr, DecidableEq
def Gen.projections.gridshift.Pass.toIdx : Gen.projections.gridshift.Pass → Int
  | .Full => 0
  | .Vertical => 1

structure Gen.projections.gridshift.Shift (α : Type) where
  x : α
  y : α
  z : α
deriving Inhabited

@[nospecialize] def Gen.projections.gridshift.TOL2 {α : Type} [Num α] : α :=
  (1.0e-12 : α) * (1.0e-12 : α)

inductive Gen.projections.gridshift.Way where
  | Forward
  | Inverse
deriving Inhabited, Repr, DecidableEq
def Gen.projections.gridshift.Way.toIdx : Gen.projections.gridshift.Way → Int
  | .Forward => 0
  | .Inverse => 1

inductive Gen.projections.gridshift.Eps where
  | Horizontal
  | Strict
deriving Inhabited, Repr, DecidableEq
def Gen.projections.gridshift.Eps.toIdx : Gen.projections.gridshift.Eps → Int
  | .Horizontal => 0
  | .Strict => 1

@[nospecialize] def Gen.projections.gridshift.REL {α : Type} [Num α] : α :=
  (1.0e-5 : α)

@[nospecialize] def Gen.projections.gridshift.Extent.epsilon {α : Type} [Num α] (self : (Gen.projections.gridshift.Extent α)) : α :=
  (self.res_x + self.res_y) * (Gen.projections.gridshift.REL (α := α) : α)

@[nospecialize] def Gen.projections.gridshift.Extent.full_world {α : Type} [Num α] (self : (Gen.projections.gridshift.Extent α)) : Bool :=
  self.geographic && (decide (((self.east - self.west) + self.res_x) ≥ ((Rs.tau : α) - (1.0e-10 : α))))

@[nospecialize] def Gen.projections.gridshift.point_in {α : Type} [Num α] (extent : (Gen.projections.gridshift.Extent α)) (x : α) (y : α) (eps : α) : Bool := Id.run do
  if ¬ (((y + eps) ≥ extent.south) ∧ ((y - eps) ≤ extent.north)) then
    return false
  if (Gen.projections.gridshift.Extent.full_world (α := α) extent) = true then
    return true
  let mut x'1 := x
  if extent.geographic = true then
    if (x'1 + eps) < extent.west then
      x'1 := x'1 + (Rs.tau : α)
    else
      if (x'1 - eps) > extent.east then
        x'1 := x'1 - (Rs.tau : α)
  return (decide ((x'1 + eps) ≥ extent.west)) && (decide ((x'1 - eps) ≤ extent.east))

inductive Gen.projections.gridshift.Hit where
  | Null
  | Grid (f0 : Int)
deriving Inhabited, Repr, DecidableEq

structure Gen.projections.gridshift.Plan where
  x : (Option Int)
  y : (Option Int)
  z : (Option Int)
  easting : Bool
  bilinear : Bool
deriving Inhabited, Repr, DecidableEq

@[nospecialize] def Gen.projections.gridshift.bilinear {α : Type} [Num α] (fx : α) (fy : α) (v00 : α) (v10 : α) (v01 : α) (v11 : α) : α := Id.run do
  let mut west := (1.0 : α) - fx
  let mut east := fx
  let mut north_w := west
  let mut north_e := east
  north_e := north_e * fy
  north_w := north_w * fy
  let south := (1.0 : α) - fy
  west := west * south
  east := east * south
  return (((west * v00) + (east * v10)) + (north_w * v01)) + (north_e * v11)

@[nospecialize] def Gen.projections.gridshift.floor_i32 {α : Type} [Num α] (value : α) : Int := Id.run do
  if ¬ ((Num.isFinite value) = true) then
    return (0 : Int)
  let floored := Num.floor value
  if (¬ ((decide ((0.0 : α) ≤ floored) && decide (floored < (2147483647.0 : α))) = true)) ∧ (floored ≥ (0.0 : α)) then
    return (0 : Int)
  if (floored < (Num.ofInt ((-(2 ^ 31)) : Int) : α)) ∨ (floored > (Num.ofInt ((2 ^ 31 - 1) : Int) : α)) then
    return (0 : Int)
  if True then
    return Rs.satInt (-(2 ^ 31)) (2 ^ 31 - 1) floored
  else
    return default

@[nospecialize] def Gen.projections.gridshift.ARCSEC {α : Type} [Num α] : α :=
  ((Num.pi : α) / (180.0 : α)) / (3600.0 : α)

@[nospecialize] def Gen.projections.gridshift.finish_shift {α : Type} [Num α] (shift : (Gen.projections.gridshift.Shift α)) (plan : Gen.projections.gridshift.Plan) : (Gen.projections.gridshift.Shift α) := Id.run do
  let mut shift := shift
  if ((plan.x.isSome = true) ∧ (plan.y.isSome = true)) ∧ (¬ (plan.easting = true)) then
    shift := ({ shift with x := shift.x * (Gen.projections.gridshift.ARCSEC (α := α) : α) } : (Gen.projections.gridshift.Shift α))
    shift := ({ shift with y := shift.y * (Gen.projections.gridshift.ARCSEC (α := α) : α) } : (Gen.projections.gridshift.Shift α))
  return shift

@[nospecialize] def Gen.projections.gridshift.g_shift {α : Type} [Num α] (plan : Gen.projections.gridshift.Plan) (take : (Int → (Option α))) : (Option (Gen.projections.gridshift.Shift α)) := do
  let (some x, some y) := (plan.x, plan.y)
    | let mut t'1 : α := default
      match plan.z with
      | some sample =>
        let t'3 ← take sample
        t'1 := t'3
      | none =>
        t'1 := (0.0 : α)
      return (← some ({ x := (0.0 : α), y := (0.0 : α), z := t'1 } : (Gen.projections.gridshift.Shift α)))
  let t'5 ← take x
  let t'6 ← take y
  let mut t'7 : α := default
  match plan.z with
  | some sample =>
    let t'9 ← take sample
    t'7 := t'9
  | none =>
    t'7 := (0.0 : α)
  let shift := ({ x := t'5, y := t'6, z := t'7 } : (Gen.projections.gridshift.Shift α))
  some ((Gen.projections.gridshift.finish_shift (α := α)) shift plan)

@[nospecialize] def Gen.projections.gridshift.quadratic {α : Type} [Num α] (t : α) (f0 : α) (f1 : α) (f2 : α) : α :=
  (let df0 := f1 - f0; let df1 := f2 - f1; let d2 := df1 - df0; (f0 + (t * df0)) + ((((0.5 : α) * t) * (t - (1.0 : α))) * d2))

@[nospecialize] def Gen.projections.gridshift.f32_from_f64 {α : Type} [Num α] (value : α) : α :=
  Num.toF32 value

@[nospecialize] def Gen.projections.gridshift.snap_index {α : Type} [Num α] (index : Int) (fraction : α) (limit : Int) : (Option (Int × α)) :=
  if index < (0 : Int) then (if (index = (-1 : Int)) ∧ (fraction > ((1.0 : α) - ((10.0 : α) * (Gen.projections.gridshift.REL (α := α) : α)))) then (some ((0 : Int), (0.0 : α))) else none) else (if (index + (1 : Int)) ≥ limit then (if ((index + (1 : Int)) = limit) ∧ (fraction < ((10.0 : α) * (Gen.projections.gridshift.REL (α := α) : α))) then (some (index - (1 : Int), (1.0 : α))) else none) else (some (index, fraction)))

@[nospecialize] def Gen.projections.gridshift.normalize_xy {α : Type} [Num α] (extent : (Gen.projections.gridshift.Extent α)) (x : α) (y : α) : (α × α) := Id.run do
  if ¬ (extent.geographic = true) then
    return (x, y)
  let eps := Gen.projections.gridshift.Extent.epsilon (α := α) extent
  let mut x'1 := x
  if x'1 < (extent.west - eps) then
    x'1 := x'1 + (Rs.tau : α)
  else
    if x'1 > (extent.east + eps) then
      x'1 := x'1 - (Rs.tau : α)
  return (x'1, y)

@[nospecialize] def Gen.projections.gridshift.GRID_NOT_FOUND {α : Type} [Num α] : String :=
  "could not find required grid(s)."

@[nospecialize] def Gen.projections.gridshift.MAX_RELOADS {α : Type} [Num α] : Int :=
  (8 : Int)

@[nospecialize] def Gen.projections.gridshift.round_factor {α : Type} [Num α] (raw : α) (factor : α) : α :=
  (Gen.projections.gridshift.f32_from_f64 (α := α)) (raw * factor)

@[nospecialize] def Gen.projections.gridshift.h_normalize {α : Type} [Num α] (extent : (Gen.projections.gridshift.Extent α)) (lon : α) (lat : α) : (α × α) := Id.run do
  let eps := Gen.projections.gridshift.Extent.epsilon (α := α) extent
  let mut east := lon - extent.west
  if (east + eps) < (0.0 : α) then
    east := east + (Rs.tau : α)
  else
    if (east - eps) > (extent.east - extent.west) then
      east := east - (Rs.tau : α)
  return (east, lat - extent.south)

@[nospecialize] def Gen.projections.gridshift.in_window {α : Type} [Num α] (t_final : α) (t_epoch : α) (t : α) : Bool :=
  ((decide (Num.eq t_final (0.0 : α))) || (decide (Num.eq t_epoch (0.0 : α)))) || ((decide (t < t_epoch)) && (decide (t_final > t_epoch)))

@[nospecialize] def Gen.projections.gridshift.wrap_mod {α : Type} [Num α] (value : α) (width : α) : α :=
  (let once := Num.rem (value + width) width; Num.rem (once + width) width)

inductive Gen.projections.gridshift.XyzIteration where
  | Direct
  | Iterative
deriving Inhabited, Repr, DecidableEq
def Gen.projections.gridshift.XyzIteration.toIdx : Gen.projections.gridshift.XyzIteration → Int
  | .Direct => 0
  | .Iterative => 1

@[nospecialize] def Gen.projections.gridshift.i32_band {α : Type} [Num α] (band : Int) : Int :=
  (if (-(2 ^ 31)) ≤ band ∧ band ≤ (2 ^ 31 - 1) then Except.ok band else Except.error ()).toOption.getD (0 : Int)

@[nospecialize] def Gen.projections.gridshift.with_files_kept_open {α : Type} [Num α] {T' : Type} [Inhabited T'] (body : (Unit → T')) : T' :=
  body ()

@[nospecialize] def Gen.projections.gridshift.KEEP_OPEN {α : Type} [Num α] : Bool :=
  false

inductive Gen.projections.gridshift.Attach where
  | ParentName
  | Extent
deriving Inhabited, Repr, DecidableEq
def Gen.projections.gridshift.Attach.toIdx : Gen.projections.gridshift.Attach → Int
  | .ParentName => 0
  | .Extent => 1

@[nospecialize] def Gen.projections.gridshift.Extent.contains {α : Type} [Num α] (self : (Gen.projections.gridshift.Extent α)) (other : (Gen.projections.gridshift.Extent α)) : Bool :=
  (((decide (other.west ≥ self.west)) && (decide (other.east ≤ self.east))) && (decide (other.south ≥ self.south))) && (decide (other.north ≤ self.north))

@[nospecialize] def Gen.projections.gridshift.lookup {α : Type} [Num α] (meta' : (Array ((Int × String) × String))) (sample : Int) (key : String) : String :=
  (Rs.mapGet meta' (sample, key)).getD default

@[nospecialize] def Gen.projections.gridshift.PAGE {α : Type} [Num α] : Int :=
  (2 : Int)

@[nospecialize] def Gen.projections.gridshift.skipped_page {α : Type} [Num α] (subfile : Int) (index : Int) : (Except Gen.projections.gridshift.Fail Bool) := do
  if (subfile ≠ (0 : Int)) ∧ (subfile ≠ (Gen.projections.gridshift.PAGE (α := α) : Int)) then
    if index = (0 : Int) then
      throw Gen.projections.gridshift.Fail.Invalid
    return true
  return false

@[nospecialize] def Gen.projections.gridshift.gtx_name {α : Type} [Num α] (name : String) : Bool :=
  Rs.endsWith (Rs.lower ((Rs.getO (Rs.split name (Rs.pAny #['/', '\\'])).reverse 0).getD name)) (Rs.pStr ".gtx")

@[nospecialize] def Gen.projections.gridshift.is_ctable2 {α : Type} [Num α] (bytes : (Array Int)) : Bool :=
  #[(67 : Int), (84 : Int), (65 : Int), (66 : Int), (76 : Int), (69 : Int), (32 : Int), (86 : Int), (50 : Int)].toList.isPrefixOf bytes.toList

@[nospecialize] def Gen.projections.gridshift.Extent.try_new {α : Type} [Num α] (domain : Gen.projections.gridshift.Domain) (west : α) (south : α) (east : α) (north : α) (res_x : α) (res_y : α) : (Except Unit (Gen.projections.gridshift.Extent α)) := do
  let geographic := decide (domain = Gen.projections.gridshift.Domain.Geographic)
  let angles_ok := (!geographic) || ((((decide ((Num.abs west) ≤ ((4.0 : α) * (Num.pi : α)))) && (decide ((Num.abs east) ≤ ((4.0 : α) * (Num.pi : α))))) && (decide ((Num.abs north) ≤ ((Num.pi : α) + (1.0e-5 : α))))) && (decide ((Num.abs south) ≤ ((Num.pi : α) + (1.0e-5 : α)))))
  if ¬ (((((angles_ok = true) ∧ (west < east)) ∧ (south < north)) ∧ (res_x > (1.0e-10 : α))) ∧ (res_y > (1.0e-10 : α))) then
    throw ()
  return ({ geographic := geographic, west := west, south := south, east := east, north := north, res_x := res_x, res_y := res_y, inv_x := (1.0 : α) / res_x, inv_y := (1.0 : α) / res_y } : (Gen.projections.gridshift.Extent α))

@[nospecialize] def Gen.projections.gridshift.le_f32 {α : Type} [Num α] (bytes : (Array Int)) (offset : Int) : (Except Gen.projections.gridshift.Fail α) := do
  let t'1 ← Rs.okOr (if offset ≤ (offset + (4 : Int)) ∧ (offset + (4 : Int)) ≤ Int.ofNat bytes.size then some (Rs.slice bytes offset (offset + (4 : Int))) else none) Gen.projections.gridshift.Fail.Invalid
  let slice := t'1
  let mut raw := Array.replicate (Int.toNat (4 : Int)) (0 : Int)
  raw := slice
  return (Num.ofBits32 (Rs.leInt raw) : α)

@[nospecialize] def Gen.projections.gridshift.le_f64 {α : Type} [Num α] (bytes : (Array Int)) (offset : Int) : (Except Gen.projections.gridshift.Fail α) := do
  let t'1 ← Rs.okOr (if offset ≤ (offset + (8 : Int)) ∧ (offset + (8 : Int)) ≤ Int.ofNat bytes.size then some (Rs.slice bytes offset (offset + (8 : Int))) else none) Gen.projections.gridshift.Fail.Invalid
  let slice := t'1
  let mut raw := Array.replicate (Int.toNat (8 : Int)) (0 : Int)
  raw := slice
  return (Num.ofBits (Rs.leInt raw) : α)

@[nospecialize] def Gen.projections.gridshift.le_i32 {α : Type} [Num α] (bytes : (Array Int)) (offset : Int) : (Except Gen.projections.gridshift.Fail Int) := do
  let t'1 ← Rs.okOr (if offset ≤ (offset + (4 : Int)) ∧ (offset + (4 : Int)) ≤ Int.ofNat bytes.size then some (Rs.slice bytes offset (offset + (4 : Int))) else none) Gen.projections.gridshift.Fail.Invalid
  let slice := t'1
  let mut raw := Array.replicate (Int.toNat (4 : Int)) (0 : Int)
  raw := slice
  return Rs.wrapI 32 (Rs.leInt raw)

@[nospecialize] def Gen.projections.gridshift.f64_u64 {α : Type} [Num α] (value : Int) : α :=
  (Num.ofInt value : α)

@[nospecialize] def Gen.projections.gridshift.be_f32 {α : Type} [Num α] (bytes : (Array Int)) (offset : Int) : (Except Gen.projections.gridshift.Fail α) := do
  let t'1 ← Rs.okOr (if offset ≤ (offset + (4 : Int)) ∧ (offset + (4 : Int)) ≤ Int.ofNat bytes.size then some (Rs.slice bytes offset (offset + (4 : Int))) else none) Gen.projections.gridshift.Fail.Invalid
  let slice := t'1
  let mut raw := Array.replicate (Int.toNat (4 : Int)) (0 : Int)
  raw := slice
  return (Num.ofBits32 (Rs.leInt raw.reverse) : α)

@[nospecialize] def Gen.projections.gridshift.be_f64 {α : Type} [Num α] (bytes : (Array Int)) (offset : Int) : (Except Gen.projections.gridshift.Fail α) := do
  let t'1 ← Rs.okOr (if offset ≤ (offset + (8 : Int)) ∧ (offset + (8 : Int)) ≤ Int.ofNat bytes.size then some (Rs.slice bytes offset (offset + (8 : Int))) else none) Gen.projections.gridshift.Fail.Invalid
  let slice := t'1
  let mut raw := Array.replicate (Int.toNat (8 : Int)) (0 : Int)
  raw := slice
  return (Num.ofBits (Rs.leInt raw.reverse) : α)

@[nospecialize] def Gen.projections.gridshift.be_i32 {α : Type} [Num α] (bytes : (Array Int)) (offset : Int) : (Except Gen.projections.gridshift.Fail Int) := do
  let t'1 ← Rs.okOr (if offset ≤ (offset + (4 : Int)) ∧ (offset + (4 : Int)) ≤ Int.ofNat bytes.size then some (Rs.slice bytes offset (offset + (4 : Int))) else none) Gen.projections.gridshift.Fail.Invalid
  let slice := t'1
  let mut raw := Array.replicate (Int.toNat (4 : Int)) (0 : Int)
  raw := slice
  return Rs.wrapI 32 (Rs.leInt raw.reverse)

@[nospecialize] def Gen.projections.gridshift.extra_keys {α : Type} [Num α] (name : String) : (Option (Array String)) :=
  match name with | "hgridshift" => some #["grids", "t_epoch", "t_final"] | "vgridshift" => some #["grids", "multiplier", "t_epoch", "t_final"] | "gridshift" => some #["grids", "interpolation", "no_z_transform", "coord_type"] | "xyzgridshift" => some #["grids", "grid_ref", "multiplier"] | _ => none

structure Gen.projections.gridshift.Restore where
  f0 : Bool
deriving Inhabited, Repr, DecidableEq

@[nospecialize] def Gen.projections.gridshift.Restore.drop {α : Type} [Num α] (self : Gen.projections.gridshift.Restore) : Gen.projections.gridshift.Restore := Id.run do
  let mut self := self
  return self

end ProjModel
