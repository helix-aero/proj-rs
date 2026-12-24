-- Written by formal/extract from src/projections/gridshift/mod.rs. Do not edit.
import ProjModel.Text
import ProjModel.Gen.angle
import ProjModel.Gen.context

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

def Gen.projections.gridshift.extra_keys {α : Type} [Num α] (name : String) : (Option (Array String)) :=
  match name with | "hgridshift" => some #["grids", "t_epoch", "t_final"] | "vgridshift" => some #["grids", "multiplier", "t_epoch", "t_final"] | "gridshift" => some #["grids", "interpolation", "no_z_transform", "coord_type"] | "xyzgridshift" => some #["grids", "grid_ref", "multiplier"] | _ => none

def Gen.projections.gridshift.ARCSEC {α : Type} [Num α] : α :=
  ((Num.pi : α) / (180.0 : α)) / (3600.0 : α)

inductive Gen.projections.gridshift.Attach where
  | ParentName
  | Extent
deriving Inhabited, Repr, DecidableEq
def Gen.projections.gridshift.Attach.toIdx : Gen.projections.gridshift.Attach → Int
  | .ParentName => 0
  | .Extent => 1

inductive Gen.projections.gridshift.Domain where
  | Geographic
  | Projected
deriving Inhabited, Repr, DecidableEq
def Gen.projections.gridshift.Domain.toIdx : Gen.projections.gridshift.Domain → Int
  | .Geographic => 0
  | .Projected => 1

inductive Gen.projections.gridshift.Eps where
  | Horizontal
  | Strict
deriving Inhabited, Repr, DecidableEq
def Gen.projections.gridshift.Eps.toIdx : Gen.projections.gridshift.Eps → Int
  | .Horizontal => 0
  | .Strict => 1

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

def Gen.projections.gridshift.Extent.contains {α : Type} [Num α] (self : (Gen.projections.gridshift.Extent α)) (other : (Gen.projections.gridshift.Extent α)) : Bool :=
  (((decide (other.west ≥ self.west)) && (decide (other.east ≤ self.east))) && (decide (other.south ≥ self.south))) && (decide (other.north ≤ self.north))

def Gen.projections.gridshift.REL {α : Type} [Num α] : α :=
  (1.0e-5 : α)

def Gen.projections.gridshift.Extent.epsilon {α : Type} [Num α] (self : (Gen.projections.gridshift.Extent α)) : α :=
  (self.res_x + self.res_y) * (Gen.projections.gridshift.REL (α := α) : α)

def Gen.projections.gridshift.Extent.full_world {α : Type} [Num α] (self : (Gen.projections.gridshift.Extent α)) : Bool :=
  self.geographic && (decide (((self.east - self.west) + self.res_x) ≥ ((Rs.tau : α) - (1.0e-10 : α))))

def Gen.projections.gridshift.Extent.try_new {α : Type} [Num α] (domain : Gen.projections.gridshift.Domain) (west : α) (south : α) (east : α) (north : α) (res_x : α) (res_y : α) : (Except Unit (Gen.projections.gridshift.Extent α)) := do
  let geographic := decide (domain = Gen.projections.gridshift.Domain.Geographic)
  let angles_ok := (!geographic) || ((((decide ((Num.abs west) ≤ ((4.0 : α) * (Num.pi : α)))) && (decide ((Num.abs east) ≤ ((4.0 : α) * (Num.pi : α))))) && (decide ((Num.abs north) ≤ ((Num.pi : α) + (1.0e-5 : α))))) && (decide ((Num.abs south) ≤ ((Num.pi : α) + (1.0e-5 : α)))))
  if ¬ (((((angles_ok = true) ∧ (west < east)) ∧ (south < north)) ∧ (res_x > (1.0e-10 : α))) ∧ (res_y > (1.0e-10 : α))) then
    throw ()
  return ({ geographic := geographic, west := west, south := south, east := east, north := north, res_x := res_x, res_y := res_y, inv_x := (1.0 : α) / res_x, inv_y := (1.0 : α) / res_y } : (Gen.projections.gridshift.Extent α))

inductive Gen.projections.gridshift.Fail where
  | Missing
  | Invalid
deriving Inhabited, Repr, DecidableEq
def Gen.projections.gridshift.Fail.toIdx : Gen.projections.gridshift.Fail → Int
  | .Missing => 0
  | .Invalid => 1

def Gen.projections.gridshift.GRID_NOT_FOUND {α : Type} [Num α] : String :=
  "could not find required grid(s)."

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

inductive Gen.projections.gridshift.Hit where
  | Null
  | Grid (f0 : Int)
deriving Inhabited, Repr, DecidableEq

structure Gen.projections.gridshift.HorizSpec (α : Type) where
  lat : Int
  lon : Int
  to_radian : α
  positive_east : Bool
deriving Inhabited

inductive Gen.projections.gridshift.Interp where
  | FromGrid
  | Bilinear
  | Biquadratic
deriving Inhabited, Repr, DecidableEq
def Gen.projections.gridshift.Interp.toIdx : Gen.projections.gridshift.Interp → Int
  | .FromGrid => 0
  | .Bilinear => 1
  | .Biquadratic => 2

def Gen.projections.gridshift.MAX_ITER {α : Type} [Num α] : Int :=
  (10 : Int)

def Gen.projections.gridshift.MAX_RELOADS {α : Type} [Num α] : Int :=
  (8 : Int)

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

def Gen.projections.gridshift.PAGE {α : Type} [Num α] : Int :=
  (2 : Int)

inductive Gen.projections.gridshift.Pass where
  | Full
  | Vertical
deriving Inhabited, Repr, DecidableEq
def Gen.projections.gridshift.Pass.toIdx : Gen.projections.gridshift.Pass → Int
  | .Full => 0
  | .Vertical => 1

structure Gen.projections.gridshift.Plan where
  x : (Option Int)
  y : (Option Int)
  z : (Option Int)
  easting : Bool
  bilinear : Bool
deriving Inhabited, Repr, DecidableEq

structure Gen.projections.gridshift.Shift (α : Type) where
  x : α
  y : α
  z : α
deriving Inhabited

def Gen.projections.gridshift.TOL2 {α : Type} [Num α] : α :=
  (1.0e-12 : α) * (1.0e-12 : α)

inductive Gen.projections.gridshift.Way where
  | Forward
  | Inverse
deriving Inhabited, Repr, DecidableEq
def Gen.projections.gridshift.Way.toIdx : Gen.projections.gridshift.Way → Int
  | .Forward => 0
  | .Inverse => 1

inductive Gen.projections.gridshift.XyzIteration where
  | Direct
  | Iterative
deriving Inhabited, Repr, DecidableEq
def Gen.projections.gridshift.XyzIteration.toIdx : Gen.projections.gridshift.XyzIteration → Int
  | .Direct => 0
  | .Iterative => 1

def Gen.projections.gridshift.grid_not_found {α : Type} [Num α] : Gen.engine.CreateError :=
  (Gen.engine.CreateError.file (α := α)) (Gen.projections.gridshift.GRID_NOT_FOUND (α := α) : String)

def Gen.projections.gridshift.as_create {α : Type} [Num α] (fail : Gen.projections.gridshift.Fail) : Gen.engine.CreateError :=
  match fail with | Gen.projections.gridshift.Fail.Missing => Gen.projections.gridshift.grid_not_found (α := α) | Gen.projections.gridshift.Fail.Invalid => Gen.projections.gridshift.grid_not_found (α := α)

def Gen.projections.gridshift.bilinear {α : Type} [Num α] (fx : α) (fy : α) (v00 : α) (v10 : α) (v01 : α) (v11 : α) : α := Id.run do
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

def Gen.projections.gridshift.f64_u64 {α : Type} [Num α] (value : Int) : α :=
  (Num.ofInt value : α)

def Gen.projections.gridshift.finish_shift {α : Type} [Num α] (shift : (Gen.projections.gridshift.Shift α)) (plan : Gen.projections.gridshift.Plan) : (Gen.projections.gridshift.Shift α) := Id.run do
  let mut shift := shift
  if ((plan.x.isSome = true) ∧ (plan.y.isSome = true)) ∧ (¬ (plan.easting = true)) then
    shift := ({ shift with x := shift.x * (Gen.projections.gridshift.ARCSEC (α := α) : α) } : (Gen.projections.gridshift.Shift α))
    shift := ({ shift with y := shift.y * (Gen.projections.gridshift.ARCSEC (α := α) : α) } : (Gen.projections.gridshift.Shift α))
  return shift

def Gen.projections.gridshift.floor_i32 {α : Type} [Num α] (value : α) : Int := Id.run do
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

def Gen.projections.gridshift.geographic_in {α : Type} [Num α] (coord : (Gen.engine.Coord α)) : (Except Gen.engine.TransformError (Gen.engine.Coord α)) := do
  if ((¬ ((Num.isFinite coord.x) = true)) ∨ (¬ ((Num.isFinite coord.y) = true))) ∨ (¬ ((Num.isFinite coord.z) = true)) then
    throw Gen.engine.TransformError.NonFinite
  if (Num.abs coord.y) > (((Num.pi : α) / (2.0 : α)) + (1.0e-12 : α)) then
    throw Gen.engine.TransformError.InvalidCoord
  let mut lon := coord.x
  if (Num.abs lon) > (Num.pi : α) then
    if (Num.abs lon) > (10.0 : α) then
      throw Gen.engine.TransformError.InvalidCoord
    lon := (Gen.angle.adjlon (α := α)) lon
  return ({ x := lon, y := coord.y, z := coord.z, t := coord.t } : (Gen.engine.Coord α))

def Gen.projections.gridshift.gtx_name {α : Type} [Num α] (name : String) : Bool :=
  Rs.endsWith (Rs.lower ((Rs.getO (Rs.split name (Rs.pAny #['/', '\\'])).reverse 0).getD name)) (Rs.pStr ".gtx")

def Gen.projections.gridshift.h_normalize {α : Type} [Num α] (extent : (Gen.projections.gridshift.Extent α)) (lon : α) (lat : α) : (α × α) := Id.run do
  let eps := Gen.projections.gridshift.Extent.epsilon (α := α) extent
  let mut east := lon - extent.west
  if (east + eps) < (0.0 : α) then
    east := east + (Rs.tau : α)
  else
    if (east - eps) > (extent.east - extent.west) then
      east := east - (Rs.tau : α)
  return (east, lat - extent.south)

def Gen.projections.gridshift.i32_band {α : Type} [Num α] (band : Int) : Int :=
  (if (-(2 ^ 31)) ≤ band ∧ band ≤ (2 ^ 31 - 1) then Except.ok band else Except.error ()).toOption.getD (0 : Int)

def Gen.projections.gridshift.in_window {α : Type} [Num α] (t_final : α) (t_epoch : α) (t : α) : Bool :=
  ((decide (Num.eq t_final (0.0 : α))) || (decide (Num.eq t_epoch (0.0 : α)))) || ((decide (t < t_epoch)) && (decide (t_final > t_epoch)))

def Gen.projections.gridshift.is_ctable2 {α : Type} [Num α] (bytes : (Array Int)) : Bool :=
  (decide ((Int.ofNat bytes.size) ≥ (10 : Int))) && (decide ((Rs.slice bytes (0 : Int) (10 : Int)) = #[(67 : Int), (84 : Int), (65 : Int), (66 : Int), (76 : Int), (69 : Int), (32 : Int), (86 : Int), (50 : Int), (46 : Int)]))

def Gen.projections.gridshift.is_grid_not_found {α : Type} [Num α] (error : Gen.engine.CreateError) : Bool :=
  match error with | Gen.engine.CreateError.Rejected _ text => (if (text = (Gen.projections.gridshift.GRID_NOT_FOUND (α := α) : String)) then true else (match error with | _ => false)) | _ => (match error with | _ => false)

def Gen.projections.gridshift.lookup {α : Type} [Num α] (meta' : (Array ((Int × String) × String))) (sample : Int) (key : String) : String :=
  (Rs.mapGet meta' (sample, key)).getD default

def Gen.projections.gridshift.normalize_xy {α : Type} [Num α] (extent : (Gen.projections.gridshift.Extent α)) (x : α) (y : α) : (α × α) := Id.run do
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

def Gen.projections.gridshift.parse_offset {α : Type} [Num α] (text : String) : (Except Gen.engine.CreateError α) := do
  if text.isEmpty = true then
    return (0.0 : α)
  Except.mapError (fun (_ : Unit) => (Gen.engine.CreateError.file (α := α)) "Invalid offset value") (Rs.parseF text : Except Unit α)

def Gen.projections.gridshift.point_in {α : Type} [Num α] (extent : (Gen.projections.gridshift.Extent α)) (x : α) (y : α) (eps : α) : Bool := Id.run do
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

def Gen.projections.gridshift.quadratic {α : Type} [Num α] (t : α) (f0 : α) (f1 : α) (f2 : α) : α :=
  (let df0 := f1 - f0; let df1 := f2 - f1; let d2 := df1 - df0; (f0 + (t * df0)) + ((((0.5 : α) * t) * (t - (1.0 : α))) * d2))

def Gen.projections.gridshift.required_grids {α : Type} [Num α] (params : Gen.engine.Params) : (Except Gen.engine.CreateError String) :=
  Rs.okOr (Gen.engine.Params.text (α := α) params "grids") ((Gen.engine.CreateError.missing (α := α)) "+grids parameter missing.")

def Gen.projections.gridshift.skipped_page {α : Type} [Num α] (subfile : Int) (index : Int) : (Except Gen.projections.gridshift.Fail Bool) := do
  if (subfile ≠ (0 : Int)) ∧ (subfile ≠ (Gen.projections.gridshift.PAGE (α := α) : Int)) then
    if index = (0 : Int) then
      throw Gen.projections.gridshift.Fail.Invalid
    return true
  return false

def Gen.projections.gridshift.snap_index {α : Type} [Num α] (index : Int) (fraction : α) (limit : Int) : (Option (Int × α)) :=
  if index < (0 : Int) then (if (index = (-1 : Int)) ∧ (fraction > ((1.0 : α) - ((10.0 : α) * (Gen.projections.gridshift.REL (α := α) : α)))) then (some ((0 : Int), (0.0 : α))) else none) else (if (index + (1 : Int)) ≥ limit then (if ((index + (1 : Int)) = limit) ∧ (fraction < ((10.0 : α) * (Gen.projections.gridshift.REL (α := α) : α))) then (some (index - (1 : Int), (1.0 : α))) else none) else (some (index, fraction)))

def Gen.projections.gridshift.wrap_mod {α : Type} [Num α] (value : α) (width : α) : α :=
  (let once := Num.rem (value + width) width; Num.rem (once + width) width)

end ProjModel
