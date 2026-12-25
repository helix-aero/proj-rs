-- Written by formal/extract from src/proj/bounds.rs. Do not edit.
import ProjModel.World

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.proj.bounds.FORWARD_LAT_LON {α : Type} [Num α] : String :=
  "+step +proj=unitconvert +xy_in=rad +xy_out=deg +step +proj=axisswap +order=2,1"

@[nospecialize] def Gen.proj.bounds.FORWARD_LON_LAT {α : Type} [Num α] : String :=
  "+step +proj=unitconvert +xy_in=rad +xy_out=deg"

@[nospecialize] def Gen.proj.bounds.INVERSE_LAT_LON {α : Type} [Num α] : String :=
  "+proj=pipeline +step +proj=axisswap +order=2,1 +step +proj=unitconvert +xy_in=deg +xy_out=rad"

@[nospecialize] def Gen.proj.bounds.INVERSE_LON_LAT {α : Type} [Num α] : String :=
  "+proj=pipeline +step +proj=unitconvert +xy_in=deg +xy_out=rad"

inductive Gen.proj.bounds.Order where
  | LonLat
  | LatLon
deriving Inhabited, Repr, DecidableEq
def Gen.proj.bounds.Order.toIdx : Gen.proj.bounds.Order → Int
  | .LonLat => 0
  | .LatLon => 1

@[nospecialize] def Gen.proj.bounds.HUGE {α : Type} [Num α] : α :=
  (Num.infinity : α)

inductive Gen.proj.bounds.Dims where
  | Two
  | Three
deriving Inhabited, Repr, DecidableEq
def Gen.proj.bounds.Dims.toIdx : Gen.proj.bounds.Dims → Int
  | .Two => 0
  | .Three => 1

structure Gen.proj.bounds.Sides where
  degree_input : Bool
  degree_output : Bool
  input_order : Gen.proj.bounds.Order
  output_order : Gen.proj.bounds.Order
  input_geocentric : Bool
deriving Inhabited, Repr, DecidableEq

@[nospecialize] def Gen.proj.bounds.find_previous_index {α : Type} [Num α] (index : Int) (data : (Array α)) : Int := Id.run do
  let last := (Int.ofNat data.size) - (1 : Int)
  let mut previous := if index = (0 : Int) then last else (index - (1 : Int))
  for _ in [0:Rs.loopFuel] do
    if ¬ ((Num.eq (Rs.idx data previous) (Gen.proj.bounds.HUGE (α := α) : α)) ∧ (previous ≠ index)) then break
    previous := if previous = (0 : Int) then last else (previous - (1 : Int))
  return previous

@[nospecialize] def Gen.proj.bounds.antimeridian_max {α : Type} [Num α] (data : (Array α)) : α := Id.run do
  let mut negative_max := -(Gen.proj.bounds.HUGE (α := α) : α)
  let mut max_value := -(Gen.proj.bounds.HUGE (α := α) : α)
  let mut negative_meridian := false
  let mut crossed := (0 : Int)
  for index in Rs.rangeI (0 : Int) (Int.ofNat data.size) do
    if Num.eq (Rs.idx data index) (Gen.proj.bounds.HUGE (α := α) : α) then
      continue
    let previous := (Gen.proj.bounds.find_previous_index (α := α)) index data
    let delta := (Rs.idx data previous) - (Rs.idx data index)
    if (delta ≥ (200.0 : α)) ∧ (¬ Num.eq delta (Gen.proj.bounds.HUGE (α := α) : α)) then
      if crossed = (0 : Int) then
        negative_max := Rs.idx data index
      crossed := crossed + (1 : Int)
      negative_meridian := true
    else
      if (delta ≤ (-200.0 : α)) ∧ (¬ Num.eq delta (Gen.proj.bounds.HUGE (α := α) : α)) then
        if crossed = (0 : Int) then
          negative_max := max_value
        negative_meridian := false
        crossed := crossed + (1 : Int)
    if ((negative_meridian = true) ∧ (((Rs.idx data index) > negative_max) ∨ (Num.eq negative_max (Gen.proj.bounds.HUGE (α := α) : α)))) ∧ (¬ Num.eq (Rs.idx data index) (Gen.proj.bounds.HUGE (α := α) : α)) then
      negative_max := Rs.idx data index
    if (((Rs.idx data index) > max_value) ∨ (Num.eq max_value (Gen.proj.bounds.HUGE (α := α) : α))) ∧ (¬ Num.eq (Rs.idx data index) (Gen.proj.bounds.HUGE (α := α) : α)) then
      max_value := Rs.idx data index
  if crossed = (2 : Int) then
    return negative_max
  else
    if crossed = (4 : Int) then
      return (180.0 : α)
    else
      return max_value

@[nospecialize] def Gen.proj.bounds.antimeridian_min {α : Type} [Num α] (data : (Array α)) : α := Id.run do
  let mut positive_min := (Gen.proj.bounds.HUGE (α := α) : α)
  let mut min_value := (Gen.proj.bounds.HUGE (α := α) : α)
  let mut crossed := (0 : Int)
  let mut positive_meridian := false
  for index in Rs.rangeI (0 : Int) (Int.ofNat data.size) do
    if Num.eq (Rs.idx data index) (Gen.proj.bounds.HUGE (α := α) : α) then
      continue
    let previous := (Gen.proj.bounds.find_previous_index (α := α)) index data
    let delta := (Rs.idx data previous) - (Rs.idx data index)
    if (delta ≥ (200.0 : α)) ∧ (¬ Num.eq delta (Gen.proj.bounds.HUGE (α := α) : α)) then
      if crossed = (0 : Int) then
        positive_min := min_value
      crossed := crossed + (1 : Int)
      positive_meridian := false
    else
      if (delta ≤ (-200.0 : α)) ∧ (¬ Num.eq delta (Gen.proj.bounds.HUGE (α := α) : α)) then
        if crossed = (0 : Int) then
          positive_min := Rs.idx data index
        crossed := crossed + (1 : Int)
        positive_meridian := true
    if (positive_meridian = true) ∧ ((Rs.idx data index) < positive_min) then
      positive_min := Rs.idx data index
    if (Rs.idx data index) < min_value then
      min_value := Rs.idx data index
  if crossed = (2 : Int) then
    return positive_min
  else
    if crossed = (4 : Int) then
      return (-180.0 : α)
    else
      return min_value

@[nospecialize] def Gen.proj.bounds.cmax {α : Type} [Num α] (a : α) (b : α) : α :=
  if a < b then b else a

@[nospecialize] def Gen.proj.bounds.cmin {α : Type} [Num α] (a : α) (b : α) : α :=
  if b < a then b else a

@[nospecialize] def Gen.proj.bounds.index_f64 {α : Type} [Num α] (index : Int) : α :=
  (Num.ofInt index : α)

@[nospecialize] def Gen.proj.bounds.map_all {α : Type} [Num α] (forward : (α → α → α → (α × α × α))) (x : (Array α)) (y : (Array α)) (z : (Array α)) : ((Array α) × (Array α) × (Array α)) := Id.run do
  let mut x := x
  let mut y := y
  let mut z := z
  for t'2 in Rs.rangeI 0 (Rs.imin (Rs.imin (Int.ofNat x.size) (Int.ofNat y.size)) (Int.ofNat z.size)) do
    let t'5 := t'2
    let t'8 := t'2
    let t'11 := t'2
    let (t'12, t'13, t'14) := forward (Rs.idx x t'5) (Rs.idx y t'8) (Rs.idx z t'11)
    x := Rs.setIdx x t'5 t'12
    y := Rs.setIdx y t'8 t'13
    z := Rs.setIdx z t'11 t'14
  return (x, y, z)

@[nospecialize] def Gen.proj.bounds.pole_in_box {α : Type} [Num α] (backward : (α → α → α → (α × α × α))) (order : Gen.proj.bounds.Order) (latitude : α) (p'3 : (Array α)) : Bool := Id.run do
  let xmin := Rs.idx p'3 0
  let ymin := Rs.idx p'3 1
  let xmax := Rs.idx p'3 2
  let ymax := Rs.idx p'3 3
  let (pole_x, pole_y) := if order = Gen.proj.bounds.Order.LonLat then ((0.0 : α), latitude) else (latitude, (0.0 : α))
  let (pole_x'1, pole_y'2, _) := backward pole_x pole_y (0.0 : α)
  return (((decide (xmin < pole_x'1)) && (decide (pole_x'1 < xmax))) && (decide (ymax > pole_y'2))) && (decide (pole_y'2 > ymin))

@[nospecialize] def Gen.proj.bounds.simple_max {α : Type} [Num α] (data : (Array α)) : α := Id.run do
  let mut max_value := Rs.idx data (0 : Int)
  for value in Rs.slice data (1 : Int) (Int.ofNat data.size) do
    if ((value > max_value) ∨ (Num.eq max_value (Gen.proj.bounds.HUGE (α := α) : α))) ∧ (¬ Num.eq value (Gen.proj.bounds.HUGE (α := α) : α)) then
      max_value := value
  return max_value

@[nospecialize] def Gen.proj.bounds.simple_min {α : Type} [Num α] (data : (Array α)) : α := Id.run do
  let mut min_value := Rs.idx data (0 : Int)
  for value in Rs.slice data (1 : Int) (Int.ofNat data.size) do
    if value < min_value then
      min_value := value
  return min_value

end ProjModel
