-- Written by formal/extract from src/projections/models/grid.rs. Do not edit.
import ProjModel.World

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

inductive Gen.projections.models.grid.Missing (α : Type) where
  | Never
  | Gtx
  | Tiff (f0 : (Option α))
deriving Inhabited

structure Gen.projections.models.grid.Grid (α : Type) where
  width : Int
  height : Int
  samples : Int
  values : (Array α)
  west : α
  south : α
  east : α
  north : α
  res_x : α
  res_y : α
  geographic : Bool
  desc : (Array String)
  unit : (Array String)
  missing : (Gen.projections.models.grid.Missing α)
deriving Inhabited

@[nospecialize] def Gen.projections.models.grid.Grid.is_missing {α : Type} [Num α] (self : (Gen.projections.models.grid.Grid α)) (value : α) : Bool :=
  match self.missing with | Gen.projections.models.grid.Missing.Never => false | Gen.projections.models.grid.Missing.Gtx => ((decide (value > (1000.0 : α))) || (decide (value < (-1000.0 : α)))) || (decide ((decide (Num.eq value (-88.88880157470703125 : α))) = true)) | Gen.projections.models.grid.Missing.Tiff marker => (Num.isNan value) || (decide ((match marker, (some value) with | some x, some y => (decide (Num.eq x y)) | none, none => true | _, _ => false) = true))

@[nospecialize] def Gen.projections.models.grid.Grid.value {α : Type} [Num α] (self : (Gen.projections.models.grid.Grid α)) (x : Int) (y : Int) (sample : Int) : (Option α) := Id.run do
  if ((x ≥ self.width) ∨ (y ≥ self.height)) ∨ (sample ≥ self.samples) then
    return none
  return Rs.getO self.values ((((y * self.width) + x) * self.samples) + sample)

@[nospecialize] def Gen.projections.models.grid.Grid.description {α : Type} [Num α] (self : (Gen.projections.models.grid.Grid α)) (sample : Int) : String :=
  (Option.map (fun (x__ : String) => x__) (Rs.getO self.desc sample)).getD ""

@[nospecialize] def Gen.projections.models.grid.Grid.unit' {α : Type} [Num α] (self : (Gen.projections.models.grid.Grid α)) (sample : Int) : String :=
  (Option.map (fun (x__ : String) => x__) (Rs.getO self.unit sample)).getD ""

@[nospecialize] def Gen.projections.models.grid.Grid.contains {α : Type} [Num α] (self : (Gen.projections.models.grid.Grid α)) (x : α) (y : α) (eps : α) : Bool := Id.run do
  if ¬ (((y + eps) ≥ self.south) ∧ ((y - eps) ≤ self.north)) then
    return false
  let mut x'1 := x
  if self.geographic = true then
    if (x'1 + eps) < self.west then
      x'1 := x'1 + ((2.0 : α) * (Num.pi : α))
    else
      if (x'1 - eps) > self.east then
        x'1 := x'1 - ((2.0 : α) * (Num.pi : α))
  return (decide ((x'1 + eps) ≥ self.west)) && (decide ((x'1 - eps) ≤ self.east))

@[nospecialize] def Gen.projections.models.grid.is_le_tiff {α : Type} [Num α] (bytes : (Array Int)) : Bool :=
  ((((decide ((Int.ofNat bytes.size) ≥ (4 : Int))) && (decide ((Rs.idx bytes (0 : Int)) = (73 : Int)))) && (decide ((Rs.idx bytes (1 : Int)) = (73 : Int)))) && (decide ((Rs.idx bytes (2 : Int)) = (42 : Int)))) && (decide ((Rs.idx bytes (3 : Int)) = (0 : Int)))

@[nospecialize] def Gen.projections.models.grid.name_ends {α : Type} [Num α] (name : String) (suffix : String) : Bool :=
  Rs.endsWith (Rs.lower ((Rs.getO (Rs.split name (Rs.pAny #['/', '\\'])).reverse 0).getD name)) (Rs.pStr suffix)

@[nospecialize] def Gen.projections.models.grid.dim {α : Type} [Num α] (value : Int) : α :=
  (Num.ofInt value : α)

@[nospecialize] def Gen.projections.models.grid.f32_at {α : Type} [Num α] (bytes : (Array Int)) (offset : Int) (little : Bool) : (Option α) := do
  let t'1 ← if offset ≤ (offset + (4 : Int)) ∧ (offset + (4 : Int)) ≤ Int.ofNat bytes.size then some (Rs.slice bytes offset (offset + (4 : Int))) else none
  let chunk := t'1
  let mut raw := Array.replicate (Int.toNat (4 : Int)) (0 : Int)
  raw := chunk
  if ¬ (little = true) then
    raw := raw.reverse
  some (Num.ofBits32 (Rs.leInt raw) : α)

@[nospecialize] def Gen.projections.models.grid.f64_at {α : Type} [Num α] (bytes : (Array Int)) (offset : Int) (little : Bool) : (Option α) := do
  let t'1 ← if offset ≤ (offset + (8 : Int)) ∧ (offset + (8 : Int)) ≤ Int.ofNat bytes.size then some (Rs.slice bytes offset (offset + (8 : Int))) else none
  let chunk := t'1
  let mut raw := Array.replicate (Int.toNat (8 : Int)) (0 : Int)
  raw := chunk
  if ¬ (little = true) then
    raw := raw.reverse
  some (Num.ofBits (Rs.leInt raw) : α)

@[nospecialize] def Gen.projections.models.grid.i32_at {α : Type} [Num α] (bytes : (Array Int)) (offset : Int) (little : Bool) : (Option Int) := do
  let t'1 ← if offset ≤ (offset + (4 : Int)) ∧ (offset + (4 : Int)) ≤ Int.ofNat bytes.size then some (Rs.slice bytes offset (offset + (4 : Int))) else none
  let chunk := t'1
  let mut raw := Array.replicate (Int.toNat (4 : Int)) (0 : Int)
  raw := chunk
  if ¬ (little = true) then
    raw := raw.reverse
  some (Rs.wrapI 32 (Rs.leInt raw))

@[nospecialize] def Gen.projections.models.grid.open_ctable2 {α : Type} [Num α] (bytes : (Array Int)) : (Option (Gen.projections.models.grid.Grid α)) := do
  if (Int.ofNat bytes.size) < (160 : Int) then
    return (← none)
  let t'1 ← (Gen.projections.models.grid.f64_at (α := α)) bytes (96 : Int) true
  let west := t'1
  let t'2 ← (Gen.projections.models.grid.f64_at (α := α)) bytes (104 : Int) true
  let south := t'2
  let t'3 ← (Gen.projections.models.grid.f64_at (α := α)) bytes (112 : Int) true
  let res_x := t'3
  let t'4 ← (Gen.projections.models.grid.f64_at (α := α)) bytes (120 : Int) true
  let res_y := t'4
  if ((((Num.abs west) > ((4.0 : α) * (Num.pi : α))) ∨ ((Num.abs south) > ((Num.pi : α) + (1.0e-5 : α)))) ∨ (res_x ≤ (1.0e-10 : α))) ∨ (res_y ≤ (1.0e-10 : α)) then
    return (← none)
  let t'5 ← (Gen.projections.models.grid.i32_at (α := α)) bytes (128 : Int) true
  let t'6 ← (if 0 ≤ t'5 ∧ t'5 ≤ (2 ^ 64 - 1) then Except.ok t'5 else Except.error ()).toOption
  let width := t'6
  let t'7 ← (Gen.projections.models.grid.i32_at (α := α)) bytes (132 : Int) true
  let t'8 ← (if 0 ≤ t'7 ∧ t'7 ≤ (2 ^ 64 - 1) then Except.ok t'7 else Except.error ()).toOption
  let height := t'8
  if (width = (0 : Int)) ∨ (height = (0 : Int)) then
    return (← none)
  let t'9 ← Rs.checkedI 0 (2 ^ 64 - 1) (width * height)
  let count := t'9
  let t'10 ← if (160 : Int) ≤ (Int.ofNat bytes.size) ∧ (Int.ofNat bytes.size) ≤ Int.ofNat bytes.size then some (Rs.slice bytes (160 : Int) (Int.ofNat bytes.size)) else none
  let data := t'10
  if (Int.tdiv (Int.ofNat data.size) (8 : Int)) < count then
    return (← none)
  let mut values : (Array α) := #[]
  for index in Rs.rangeI (0 : Int) count do
    let t'11 ← (Gen.projections.models.grid.f32_at (α := α)) data (index * (8 : Int)) true
    let east := t'11
    let t'12 ← (Gen.projections.models.grid.f32_at (α := α)) data ((index * (8 : Int)) + (4 : Int)) true
    let north := t'12
    values := values.push east
    values := values.push north
  some ({ width := width, height := height, samples := (2 : Int), values := values, west := west, south := south, east := west + (res_x * ((Gen.projections.models.grid.dim (α := α)) (width - (1 : Int)))), north := south + (res_y * ((Gen.projections.models.grid.dim (α := α)) (height - (1 : Int)))), res_x := res_x, res_y := res_y, geographic := true, desc := #["east", "north"], unit := #["", ""], missing := Gen.projections.models.grid.Missing.Never } : (Gen.projections.models.grid.Grid α))

@[nospecialize] def Gen.projections.models.grid.DEG_TO_RAD {α : Type} [Num α] : α :=
  (Num.pi : α) / (180.0 : α)

@[nospecialize] def Gen.projections.models.grid.open_gtx {α : Type} [Num α] (bytes : (Array Int)) : (Option (Gen.projections.models.grid.Grid α)) := do
  if (Int.ofNat bytes.size) < (40 : Int) then
    return (← none)
  let t'1 ← (Gen.projections.models.grid.f64_at (α := α)) bytes (0 : Int) false
  let yorigin := t'1
  let t'2 ← (Gen.projections.models.grid.f64_at (α := α)) bytes (8 : Int) false
  let mut xorigin := t'2
  let t'3 ← (Gen.projections.models.grid.f64_at (α := α)) bytes (16 : Int) false
  let ystep := t'3
  let t'4 ← (Gen.projections.models.grid.f64_at (α := α)) bytes (24 : Int) false
  let xstep := t'4
  let t'5 ← (Gen.projections.models.grid.i32_at (α := α)) bytes (32 : Int) false
  let rows := t'5
  let t'6 ← (Gen.projections.models.grid.i32_at (α := α)) bytes (36 : Int) false
  let columns := t'6
  if ((((columns ≤ (0 : Int)) ∨ (rows ≤ (0 : Int))) ∨ (¬ ((decide ((-360.0 : α) ≤ xorigin) && decide (xorigin ≤ (360.0 : α))) = true))) ∨ (¬ ((decide ((-90.0 : α) ≤ yorigin) && decide (yorigin ≤ (90.0 : α))) = true))) ∨ (¬ ((xstep > (0.0 : α)) ∧ (ystep > (0.0 : α)))) then
    return (← none)
  if xorigin ≥ (180.0 : α) then
    xorigin := xorigin - (360.0 : α)
  let t'7 ← (if 0 ≤ columns ∧ columns ≤ (2 ^ 64 - 1) then Except.ok columns else Except.error ()).toOption
  let width := t'7
  let t'8 ← (if 0 ≤ rows ∧ rows ≤ (2 ^ 64 - 1) then Except.ok rows else Except.error ()).toOption
  let height := t'8
  let t'9 ← Rs.checkedI 0 (2 ^ 64 - 1) (width * height)
  let count := t'9
  let t'10 ← Rs.checkedI 0 (2 ^ 64 - 1) (count * (4 : Int))
  let t'11 ← Rs.checkedI 0 (2 ^ 64 - 1) (t'10 + (40 : Int))
  let t'12 ← if (40 : Int) ≤ t'11 ∧ t'11 ≤ Int.ofNat bytes.size then some (Rs.slice bytes (40 : Int) t'11) else none
  let data := t'12
  let mut values : (Array α) := #[]
  for index in Rs.rangeI (0 : Int) count do
    let t'13 ← (Gen.projections.models.grid.f32_at (α := α)) data (index * (4 : Int)) false
    values := values.push t'13
  let west := xorigin * (Gen.projections.models.grid.DEG_TO_RAD (α := α) : α)
  let south := yorigin * (Gen.projections.models.grid.DEG_TO_RAD (α := α) : α)
  let res_x := xstep * (Gen.projections.models.grid.DEG_TO_RAD (α := α) : α)
  let res_y := ystep * (Gen.projections.models.grid.DEG_TO_RAD (α := α) : α)
  some ({ width := width, height := height, samples := (1 : Int), values := values, west := west, south := south, east := west + (res_x * ((Gen.projections.models.grid.dim (α := α)) (width - (1 : Int)))), north := south + (res_y * ((Gen.projections.models.grid.dim (α := α)) (height - (1 : Int)))), res_x := res_x, res_y := res_y, geographic := true, desc := #[""], unit := #[""], missing := Gen.projections.models.grid.Missing.Gtx } : (Gen.projections.models.grid.Grid α))

@[nospecialize] def Gen.projections.models.grid.Missing.beq {α : Type} [Num α] (a b : (Gen.projections.models.grid.Missing α)) : Bool :=
  match a, b with
  | .Never , .Never  => true
  | .Gtx , .Gtx  => true
  | .Tiff x0, .Tiff y0 => (match x0, y0 with | some x, some y => (decide (Num.eq x y)) | none, none => true | _, _ => false)
  | _, _ => false

end ProjModel
