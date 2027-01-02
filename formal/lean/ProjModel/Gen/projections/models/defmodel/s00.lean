-- Written by formal/extract from src/projections/models/defmodel.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.projections.models.json

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

inductive Gen.projections.models.defmodel.Displacement where
  | None
  | Horizontal
  | Vertical
  | ThreeD
deriving Inhabited, Repr, DecidableEq
def Gen.projections.models.defmodel.Displacement.toIdx : Gen.projections.models.defmodel.Displacement → Int
  | .None => 0
  | .Horizontal => 1
  | .Vertical => 2
  | .ThreeD => 3

structure Gen.projections.models.defmodel.SpatialExtent (α : Type) where
  minx : α
  miny : α
  maxx : α
  maxy : α
deriving Inhabited

structure Gen.projections.models.defmodel.SpatialModel where
  model_type : String
  interpolation_method : String
  filename : String
  md5_checksum : String
deriving Inhabited, Repr, DecidableEq

inductive Gen.projections.models.defmodel.Bound where
  | Zero
  | Constant
  | Linear
deriving Inhabited, Repr, DecidableEq
def Gen.projections.models.defmodel.Bound.toIdx : Gen.projections.models.defmodel.Bound → Int
  | .Zero => 0
  | .Constant => 1
  | .Linear => 2

structure Gen.projections.models.defmodel.Epoch (α : Type) where
  text : String
  decimal_year : α
deriving Inhabited

structure Gen.projections.models.defmodel.EpochScaleFactor (α : Type) where
  epoch : (Gen.projections.models.defmodel.Epoch α)
  scale_factor : α
deriving Inhabited

inductive Gen.projections.models.defmodel.TimeFunction (α : Type) where
  | Constant
  | Velocity (reference_epoch : (Gen.projections.models.defmodel.Epoch α))
  | Step (step_epoch : (Gen.projections.models.defmodel.Epoch α))
  | ReverseStep (step_epoch : (Gen.projections.models.defmodel.Epoch α))
  | Piecewise (before_first : Gen.projections.models.defmodel.Bound) (after_last : Gen.projections.models.defmodel.Bound) (model : (Array (Gen.projections.models.defmodel.EpochScaleFactor α)))
  | Exponential (reference_epoch : (Gen.projections.models.defmodel.Epoch α)) (end_epoch : (Option (Gen.projections.models.defmodel.Epoch α))) (relaxation_constant : α) (before_scale_factor : α) (initial_scale_factor : α) (final_scale_factor : α)
deriving Inhabited

structure Gen.projections.models.defmodel.Component (α : Type) where
  description : String
  displacement : Gen.projections.models.defmodel.Displacement
  uncertainty_type : String
  horizontal_uncertainty : α
  vertical_uncertainty : α
  extent : (Gen.projections.models.defmodel.SpatialExtent α)
  spatial_model : Gen.projections.models.defmodel.SpatialModel
  time_function : (Gen.projections.models.defmodel.TimeFunction α)
deriving Inhabited

inductive Gen.projections.models.defmodel.DefmodelError where
  | Parsing (f0 : String)
  | Evaluator (f0 : String)
deriving Inhabited, Repr, DecidableEq

structure Gen.projections.models.defmodel.Authority where
  name : String
  url : String
  address : String
  email : String
deriving Inhabited, Repr, DecidableEq

structure Gen.projections.models.defmodel.Link where
  href : String
  rel : String
  type_ : String
  title : String
deriving Inhabited, Repr, DecidableEq

structure Gen.projections.models.defmodel.TimeExtent (α : Type) where
  first : (Gen.projections.models.defmodel.Epoch α)
  last : (Gen.projections.models.defmodel.Epoch α)
deriving Inhabited

structure Gen.projections.models.defmodel.MasterFile (α : Type) where
  file_type : String
  format_version : String
  name : String
  version : String
  license : String
  description : String
  publication_date : String
  authority : Gen.projections.models.defmodel.Authority
  links : (Array Gen.projections.models.defmodel.Link)
  source_crs : String
  target_crs : String
  definition_crs : String
  reference_epoch : String
  uncertainty_reference_epoch : String
  horizontal_offset_unit : String
  vertical_offset_unit : String
  horizontal_uncertainty_type : String
  horizontal_uncertainty_unit : String
  vertical_uncertainty_type : String
  vertical_uncertainty_unit : String
  horizontal_offset_method : String
  extent : (Gen.projections.models.defmodel.SpatialExtent α)
  time_extent : (Gen.projections.models.defmodel.TimeExtent α)
  components : (Array (Gen.projections.models.defmodel.Component α))
deriving Inhabited

structure Gen.projections.models.defmodel.Grid (α : Type) where
  min_x : α
  min_y : α
  res_x : α
  res_y : α
  width : Int
  height : Int
  long_lat_offset : (Int → Int → (Option (α × α)))
  long_lat_z_offset : (Int → Int → (Option (α × α × α)))
  easting_northing_offset : (Int → Int → (Option (α × α)))
  easting_northing_z_offset : (Int → Int → (Option (α × α × α)))
  z_offset : (Int → Int → (Option α))
deriving Inhabited

structure Gen.projections.models.defmodel.GridSet (α : Type) where
  grid_at : (α → α → (Option (Gen.projections.models.defmodel.Grid α)))
deriving Inhabited

structure Gen.projections.models.defmodel.Slot (α : Type) where
  bilinear : Bool
  grid_set : (Option (Gen.projections.models.defmodel.GridSet α))
deriving Inhabited

structure Gen.projections.models.defmodel.Evaluator (α : Type) where
  model : (Gen.projections.models.defmodel.MasterFile α)
  slots : (Array (Gen.projections.models.defmodel.Slot α))
  geographic : Bool
  horizontal_degree : Bool
  addition : Bool
  a : α
  b : α
  es : α
deriving Inhabited

structure Gen.projections.models.defmodel.GridProvider (α : Type) where
  open' : (String → (Option (Gen.projections.models.defmodel.GridSet α)))
  is_geographic_crs : (String → Bool)
deriving Inhabited

@[nospecialize] def Gen.projections.models.defmodel.MasterFile.definition_crs' {α : Type} [Num α] (self : (Gen.projections.models.defmodel.MasterFile α)) : String :=
  self.definition_crs

@[nospecialize] def Gen.projections.models.defmodel.eval_error {α : Type} [Num α] {T' : Type} [Inhabited T'] (message : String) : (Except Gen.projections.models.defmodel.DefmodelError T') :=
  .error (Gen.projections.models.defmodel.DefmodelError.Evaluator message)

@[nospecialize] def Gen.projections.models.defmodel.Evaluator.new {α : Type} [Num α] (model : (Gen.projections.models.defmodel.MasterFile α)) (provider : (Gen.projections.models.defmodel.GridProvider α)) (a : α) (b : α) : (Except Gen.projections.models.defmodel.DefmodelError (Gen.projections.models.defmodel.Evaluator α)) := do
  let geographic := provider.is_geographic_crs (Gen.projections.models.defmodel.MasterFile.definition_crs' (α := α) model)
  let horizontal_degree := decide (model.horizontal_offset_unit = "degree")
  let addition := decide (model.horizontal_offset_method = "addition")
  if (¬ (geographic = true)) ∧ (horizontal_degree = true) then
    return (← ((Gen.projections.models.defmodel.eval_error (α := α)) "definition_crs = projected CRS and horizontal_offset_unit = degree are incompatible" : (Except Gen.projections.models.defmodel.DefmodelError (Gen.projections.models.defmodel.Evaluator α))))
  if (¬ (geographic = true)) ∧ (¬ (addition = true)) then
    return (← ((Gen.projections.models.defmodel.eval_error (α := α)) "definition_crs = projected CRS and horizontal_offset_method = geocentric are incompatible" : (Except Gen.projections.models.defmodel.DefmodelError (Gen.projections.models.defmodel.Evaluator α))))
  let mut slots : (Array (Gen.projections.models.defmodel.Slot α)) := #[]
  for component in model.components do
    let bilinear := decide (component.spatial_model.interpolation_method = "bilinear")
    if (¬ (geographic = true)) ∧ (¬ (bilinear = true)) then
      return (← ((Gen.projections.models.defmodel.eval_error (α := α)) "definition_crs = projected CRS and interpolation_method = geocentric_bilinear are incompatible" : (Except Gen.projections.models.defmodel.DefmodelError (Gen.projections.models.defmodel.Evaluator α))))
    let mut t'1 : (Option (Gen.projections.models.defmodel.GridSet α)) := default
    if component.displacement = Gen.projections.models.defmodel.Displacement.None then
      t'1 := none
    else
      let filename := component.spatial_model.filename
      let t'2 ← Rs.okOr (provider.open' filename) (Gen.projections.models.defmodel.DefmodelError.Evaluator ("cannot open grid \"" ++ filename ++ "\""))
      let set := t'2
      t'1 := some set
    let grid_set := t'1
    slots := slots.push ({ bilinear := bilinear, grid_set := grid_set } : (Gen.projections.models.defmodel.Slot α))
  return ({ model := model, slots := slots, geographic := geographic, horizontal_degree := horizontal_degree, addition := addition, a := a, b := b, es := (1.0 : α) - ((b * b) / (a * a)) } : (Gen.projections.models.defmodel.Evaluator α))

@[nospecialize] def Gen.projections.models.defmodel.parsing {α : Type} [Num α] {T' : Type} [Inhabited T'] (message : String) : (Except Gen.projections.models.defmodel.DefmodelError T') :=
  .error (Gen.projections.models.defmodel.DefmodelError.Parsing message)

@[nospecialize] def Gen.projections.models.defmodel.Displacement.parse {α : Type} [Num α] (text : String) : (Except Gen.projections.models.defmodel.DefmodelError Gen.projections.models.defmodel.Displacement) :=
  match text with | "none" => .ok Gen.projections.models.defmodel.Displacement.None | "horizontal" => .ok Gen.projections.models.defmodel.Displacement.Horizontal | "vertical" => .ok Gen.projections.models.defmodel.Displacement.Vertical | "3d" => .ok Gen.projections.models.defmodel.Displacement.ThreeD | _ => ((Gen.projections.models.defmodel.parsing (α := α)) "Unsupported value for displacement_type" : (Except Gen.projections.models.defmodel.DefmodelError Gen.projections.models.defmodel.Displacement))

@[nospecialize] def Gen.projections.models.defmodel.member {α : Type} [Num α] (object : (Array (String × (Gen.projections.models.json.Value α)))) (key : String) : (Except Gen.projections.models.defmodel.DefmodelError (Gen.projections.models.json.Value α)) :=
  Rs.okOr (Rs.mapGet object key) (Gen.projections.models.defmodel.DefmodelError.Parsing ("Missing \"" ++ key ++ "\" key"))

@[nospecialize] def Gen.projections.models.defmodel.req_array {α : Type} [Num α] (object : (Array (String × (Gen.projections.models.json.Value α)))) (key : String) : (Except Gen.projections.models.defmodel.DefmodelError (Array (Gen.projections.models.json.Value α))) := do
  let t'1 ← (Gen.projections.models.defmodel.member (α := α)) object key
  Rs.okOr (Gen.projections.models.json.Value.as_array (α := α) t'1) (Gen.projections.models.defmodel.DefmodelError.Parsing ("The value of \"" ++ key ++ "\" should be a array"))

@[nospecialize] def Gen.projections.models.defmodel.req_object {α : Type} [Num α] (object : (Array (String × (Gen.projections.models.json.Value α)))) (key : String) : (Except Gen.projections.models.defmodel.DefmodelError (Array (String × (Gen.projections.models.json.Value α)))) := do
  let t'1 ← (Gen.projections.models.defmodel.member (α := α)) object key
  Rs.okOr (Gen.projections.models.json.Value.as_object (α := α) t'1) (Gen.projections.models.defmodel.DefmodelError.Parsing ("The value of \"" ++ key ++ "\" should be a object"))

@[nospecialize] def Gen.projections.models.defmodel.req_string {α : Type} [Num α] (object : (Array (String × (Gen.projections.models.json.Value α)))) (key : String) : (Except Gen.projections.models.defmodel.DefmodelError String) := do
  let t'1 ← (Gen.projections.models.defmodel.member (α := α)) object key
  Rs.okOr (Option.map (fun (x__ : String) => x__) (Gen.projections.models.json.Value.as_str (α := α) t'1)) (Gen.projections.models.defmodel.DefmodelError.Parsing ("The value of \"" ++ key ++ "\" should be a string"))

@[nospecialize] def Gen.projections.models.defmodel.SpatialExtent.parse {α : Type} [Num α] (object : (Array (String × (Gen.projections.models.json.Value α)))) : (Except Gen.projections.models.defmodel.DefmodelError (Gen.projections.models.defmodel.SpatialExtent α)) := do
  let t'1 ← (Gen.projections.models.defmodel.req_string (α := α)) object "type"
  if t'1 ≠ "bbox" then
    return (← ((Gen.projections.models.defmodel.parsing (α := α)) "unsupported type of extent" : (Except Gen.projections.models.defmodel.DefmodelError (Gen.projections.models.defmodel.SpatialExtent α))))
  let t'2 ← (Gen.projections.models.defmodel.req_object (α := α)) object "parameters"
  let t'3 ← (Gen.projections.models.defmodel.req_array (α := α)) t'2 "bbox"
  let bbox := t'3
  if (Int.ofNat bbox.size) ≠ (4 : Int) then
    return (← ((Gen.projections.models.defmodel.parsing (α := α)) "bbox is not an array of 4 numeric elements" : (Except Gen.projections.models.defmodel.DefmodelError (Gen.projections.models.defmodel.SpatialExtent α))))
  let mut values := Array.replicate (Int.toNat (4 : Int)) (0.0 : α)
  for t'5 in Rs.rangeI 0 (Rs.imin (Int.ofNat values.size) (Int.ofNat bbox.size)) do
    let t'8 := t'5
    let item := Rs.idx bbox t'5
    let t'9 ← Rs.okOr (Gen.projections.models.json.Value.as_f64 (α := α) item) (Gen.projections.models.defmodel.DefmodelError.Parsing "bbox is not an array of 4 numeric elements")
    values := Rs.setIdx values t'8 t'9
  return ({ minx := Rs.idx values (0 : Int), miny := Rs.idx values (1 : Int), maxx := Rs.idx values (2 : Int), maxy := Rs.idx values (3 : Int) } : (Gen.projections.models.defmodel.SpatialExtent α))

@[nospecialize] def Gen.projections.models.defmodel.opt_string {α : Type} [Num α] (object : (Array (String × (Gen.projections.models.json.Value α)))) (key : String) : (Except Gen.projections.models.defmodel.DefmodelError String) :=
  if (Rs.mapHas object key) = true then ((Gen.projections.models.defmodel.req_string (α := α)) object key) else (.ok "")

@[nospecialize] def Gen.projections.models.defmodel.SpatialModel.parse {α : Type} [Num α] (object : (Array (String × (Gen.projections.models.json.Value α)))) : (Except Gen.projections.models.defmodel.DefmodelError Gen.projections.models.defmodel.SpatialModel) := do
  let t'1 ← (Gen.projections.models.defmodel.req_string (α := α)) object "type"
  let model_type := t'1
  let t'2 ← (Gen.projections.models.defmodel.req_string (α := α)) object "interpolation_method"
  let interpolation_method := t'2
  if (interpolation_method ≠ "bilinear") ∧ (interpolation_method ≠ "geocentric_bilinear") then
    return (← ((Gen.projections.models.defmodel.parsing (α := α)) "Unsupported value for interpolation_method" : (Except Gen.projections.models.defmodel.DefmodelError Gen.projections.models.defmodel.SpatialModel)))
  let t'3 ← (Gen.projections.models.defmodel.req_string (α := α)) object "filename"
  let t'4 ← (Gen.projections.models.defmodel.opt_string (α := α)) object "md5_checksum"
  return ({ model_type := model_type, interpolation_method := interpolation_method, filename := t'3, md5_checksum := t'4 } : Gen.projections.models.defmodel.SpatialModel)

@[nospecialize] def Gen.projections.models.defmodel.Bound.parse {α : Type} [Num α] (text : String) (message : String) : (Except Gen.projections.models.defmodel.DefmodelError Gen.projections.models.defmodel.Bound) :=
  match text with | "zero" => .ok Gen.projections.models.defmodel.Bound.Zero | "constant" => .ok Gen.projections.models.defmodel.Bound.Constant | "linear" => .ok Gen.projections.models.defmodel.Bound.Linear | _ => ((Gen.projections.models.defmodel.parsing (α := α)) message : (Except Gen.projections.models.defmodel.DefmodelError Gen.projections.models.defmodel.Bound))

@[nospecialize] def Gen.projections.models.defmodel.iso8601_to_decimal_year {α : Type} [Num α] (text : String) : (Option α) := do
  let bytes := Rs.bytes text
  if (((((((Int.ofNat bytes.size) ≠ (20 : Int)) ∨ ((Rs.idx bytes (4 : Int)) ≠ (45 : Int))) ∨ ((Rs.idx bytes (7 : Int)) ≠ (45 : Int))) ∨ ((Rs.idx bytes (10 : Int)) ≠ (84 : Int))) ∨ ((Rs.idx bytes (13 : Int)) ≠ (58 : Int))) ∨ ((Rs.idx bytes (16 : Int)) ≠ (58 : Int))) ∨ ((Rs.idx bytes (19 : Int)) ≠ (90 : Int)) then
    return (← none)
  let field := (fun (range : (Int × Int)) => (do
          let t'1 ← (Rs.fromUtf8 (Rs.slice bytes range.1 range.2)).toOption
          (Rs.parseInt (-(2 ^ 31)) (2 ^ 31 - 1) t'1).toOption))
  let t'2 ← field ((0 : Int), (4 : Int))
  let year := t'2
  let t'3 ← field ((5 : Int), (7 : Int))
  let month := t'3
  let t'4 ← field ((8 : Int), (10 : Int))
  let day := t'4
  let t'5 ← field ((11 : Int), (13 : Int))
  let hour := t'5
  let t'6 ← field ((14 : Int), (16 : Int))
  let minute := t'6
  let t'7 ← field ((17 : Int), (19 : Int))
  let second := t'7
  if (((((year < (1582 : Int)) ∨ (¬ ((decide ((1 : Int) ≤ month) && decide (month ≤ (12 : Int))) = true))) ∨ (¬ ((decide ((1 : Int) ≤ day) && decide (day ≤ (31 : Int))) = true))) ∨ (¬ ((decide ((0 : Int) ≤ hour) && decide (hour < (24 : Int))) = true))) ∨ (¬ ((decide ((0 : Int) ≤ minute) && decide (minute < (60 : Int))) = true))) ∨ (¬ ((decide ((0 : Int) ≤ second) && decide (second < (61 : Int))) = true)) then
    return (← none)
  let leap := ((decide ((Int.tmod year (4 : Int)) = (0 : Int))) && (decide ((Int.tmod year (100 : Int)) ≠ (0 : Int)))) || (decide ((Int.tmod year (400 : Int)) = (0 : Int)))
  let table := if leap = true then #[(31 : Int), (29 : Int), (31 : Int), (30 : Int), (31 : Int), (30 : Int),
    (31 : Int), (31 : Int), (30 : Int), (31 : Int), (30 : Int), (31 : Int)] else #[(31 : Int), (28 : Int), (31 : Int), (30 : Int), (31 : Int), (30 : Int),
    (31 : Int), (31 : Int), (30 : Int), (31 : Int), (30 : Int), (31 : Int)]
  let t'8 ← (if 0 ≤ (month - (1 : Int)) ∧ (month - (1 : Int)) ≤ (2 ^ 64 - 1) then Except.ok (month - (1 : Int)) else Except.error ()).toOption
  let month_index := t'8
  if day > (Rs.idx table month_index) then
    return (← none)
  let day_in_year := (day - (1 : Int)) + (Rs.sumI (Rs.slice table 0 month_index))
  let seconds := ((((Num.ofInt day_in_year : α) * (86400.0 : α)) + ((Num.ofInt hour : α) * (3600.0 : α))) + ((Num.ofInt minute : α) * (60.0 : α))) + (Num.ofInt second : α)
  let length := if leap = true then ((86400.0 : α) * (366.0 : α)) else ((86400.0 : α) * (365.0 : α))
  some ((Num.ofInt year : α) + (seconds / length))

@[nospecialize] def Gen.projections.models.defmodel.decimal_year_from_iso8601 {α : Type} [Num α] (text : String) : (Except Gen.projections.models.defmodel.DefmodelError α) :=
  Rs.okOr ((Gen.projections.models.defmodel.iso8601_to_decimal_year (α := α)) text) (Gen.projections.models.defmodel.DefmodelError.Parsing ("Wrong formatting / invalid date-time for " ++ text))

@[nospecialize] def Gen.projections.models.defmodel.Epoch.parse {α : Type} [Num α] (text : String) : (Except Gen.projections.models.defmodel.DefmodelError (Gen.projections.models.defmodel.Epoch α)) := do
  let mut t'1 : α := default
  if text.isEmpty = true then
    t'1 := (0.0 : α)
  else
    let t'2 ← (Gen.projections.models.defmodel.decimal_year_from_iso8601 (α := α)) text
    t'1 := t'2
  let decimal_year := t'1
  return ({ text := text, decimal_year := decimal_year } : (Gen.projections.models.defmodel.Epoch α))

@[nospecialize] def Gen.projections.models.defmodel.req_number {α : Type} [Num α] (object : (Array (String × (Gen.projections.models.json.Value α)))) (key : String) : (Except Gen.projections.models.defmodel.DefmodelError α) := do
  let t'1 ← (Gen.projections.models.defmodel.member (α := α)) object key
  Rs.okOr (Gen.projections.models.json.Value.as_f64 (α := α) t'1) (Gen.projections.models.defmodel.DefmodelError.Parsing ("The value of \"" ++ key ++ "\" should be a number"))

@[nospecialize] def Gen.projections.models.defmodel.TimeFunction.parse {α : Type} [Num α] (object : (Array (String × (Gen.projections.models.json.Value α)))) : (Except Gen.projections.models.defmodel.DefmodelError (Gen.projections.models.defmodel.TimeFunction α)) := do
  let t'1 ← (Gen.projections.models.defmodel.req_string (α := α)) object "type"
  let kind := t'1
  if kind = "constant" then
    return Gen.projections.models.defmodel.TimeFunction.Constant
  let t'2 ← (Gen.projections.models.defmodel.req_object (α := α)) object "parameters"
  let parameters := t'2
  match kind with
  | "velocity" =>
    let t'4 ← (Gen.projections.models.defmodel.req_string (α := α)) parameters "reference_epoch"
    let t'5 ← (Gen.projections.models.defmodel.Epoch.parse (α := α)) t'4
    return Gen.projections.models.defmodel.TimeFunction.Velocity t'5
  | "step" =>
    let t'7 ← (Gen.projections.models.defmodel.req_string (α := α)) parameters "step_epoch"
    let t'8 ← (Gen.projections.models.defmodel.Epoch.parse (α := α)) t'7
    return Gen.projections.models.defmodel.TimeFunction.Step t'8
  | "reverse_step" =>
    let t'10 ← (Gen.projections.models.defmodel.req_string (α := α)) parameters "step_epoch"
    let t'11 ← (Gen.projections.models.defmodel.Epoch.parse (α := α)) t'10
    return Gen.projections.models.defmodel.TimeFunction.ReverseStep t'11
  | "piecewise" =>
    let t'13 ← (Gen.projections.models.defmodel.req_string (α := α)) parameters "before_first"
    let t'14 ← (Gen.projections.models.defmodel.Bound.parse (α := α)) t'13 "Unsupported value for before_first"
    let before_first := t'14
    let t'15 ← (Gen.projections.models.defmodel.req_string (α := α)) parameters "after_last"
    let t'16 ← (Gen.projections.models.defmodel.Bound.parse (α := α)) t'15 "Unsupported value for afterLast"
    let after_last := t'16
    let mut model : (Array (Gen.projections.models.defmodel.EpochScaleFactor α)) := #[]
    let t'17 ← (Gen.projections.models.defmodel.req_array (α := α)) parameters "model"
    for item in t'17 do
      let t'18 ← Rs.okOr (Gen.projections.models.json.Value.as_object (α := α) item) (Gen.projections.models.defmodel.DefmodelError.Parsing "model[] element is not an object")
      let row := t'18
      let t'19 ← (Gen.projections.models.defmodel.req_string (α := α)) row "epoch"
      let t'20 ← (Gen.projections.models.defmodel.Epoch.parse (α := α)) t'19
      let t'21 ← (Gen.projections.models.defmodel.req_number (α := α)) row "scale_factor"
      model := model.push ({ epoch := t'20, scale_factor := t'21 } : (Gen.projections.models.defmodel.EpochScaleFactor α))
    return Gen.projections.models.defmodel.TimeFunction.Piecewise before_first after_last model
  | "exponential" =>
    let t'23 ← (Gen.projections.models.defmodel.req_string (α := α)) parameters "reference_epoch"
    let t'24 ← (Gen.projections.models.defmodel.Epoch.parse (α := α)) t'23
    let reference_epoch := t'24
    let t'25 ← (Gen.projections.models.defmodel.opt_string (α := α)) parameters "end_epoch"
    let end_text := t'25
    let mut t'26 : (Option (Gen.projections.models.defmodel.Epoch α)) := default
    if end_text.isEmpty = true then
      t'26 := none
    else
      let t'27 ← (Gen.projections.models.defmodel.Epoch.parse (α := α)) end_text
      t'26 := some t'27
    let end_epoch := t'26
    let t'28 ← (Gen.projections.models.defmodel.req_number (α := α)) parameters "relaxation_constant"
    let relaxation_constant := t'28
    if relaxation_constant ≤ (0.0 : α) then
      return (← ((Gen.projections.models.defmodel.parsing (α := α)) "Invalid value for relaxation_constant" : (Except Gen.projections.models.defmodel.DefmodelError (Gen.projections.models.defmodel.TimeFunction α))))
    let t'29 ← (Gen.projections.models.defmodel.req_number (α := α)) parameters "before_scale_factor"
    let t'30 ← (Gen.projections.models.defmodel.req_number (α := α)) parameters "initial_scale_factor"
    let t'31 ← (Gen.projections.models.defmodel.req_number (α := α)) parameters "final_scale_factor"
    return Gen.projections.models.defmodel.TimeFunction.Exponential reference_epoch end_epoch relaxation_constant t'29 t'30 t'31
  | other =>
    ((Gen.projections.models.defmodel.parsing (α := α)) ("Unsupported type of time function: " ++ other) : (Except Gen.projections.models.defmodel.DefmodelError (Gen.projections.models.defmodel.TimeFunction α)))

@[nospecialize] def Gen.projections.models.defmodel.opt_number {α : Type} [Num α] (object : (Array (String × (Gen.projections.models.json.Value α)))) (key : String) : (Except Gen.projections.models.defmodel.DefmodelError α) :=
  if (Rs.mapHas object key) = true then ((Gen.projections.models.defmodel.req_number (α := α)) object key) else (.ok (Num.nan : α))

@[nospecialize] def Gen.projections.models.defmodel.Component.parse {α : Type} [Num α] (value : (Gen.projections.models.json.Value α)) : (Except Gen.projections.models.defmodel.DefmodelError (Gen.projections.models.defmodel.Component α)) := do
  let t'1 ← Rs.okOr (Gen.projections.models.json.Value.as_object (α := α) value) (Gen.projections.models.defmodel.DefmodelError.Parsing "component is not an object")
  let object := t'1
  let t'2 ← (Gen.projections.models.defmodel.opt_string (α := α)) object "description"
  let description := t'2
  let t'3 ← (Gen.projections.models.defmodel.req_object (α := α)) object "extent"
  let t'4 ← (Gen.projections.models.defmodel.SpatialExtent.parse (α := α)) t'3
  let extent := t'4
  let t'5 ← (Gen.projections.models.defmodel.req_string (α := α)) object "displacement_type"
  let t'6 ← (Gen.projections.models.defmodel.Displacement.parse (α := α)) t'5
  let displacement := t'6
  let t'7 ← (Gen.projections.models.defmodel.req_string (α := α)) object "uncertainty_type"
  let uncertainty_type := t'7
  let t'8 ← (Gen.projections.models.defmodel.opt_number (α := α)) object "horizontal_uncertainty"
  let horizontal_uncertainty := t'8
  let t'9 ← (Gen.projections.models.defmodel.opt_number (α := α)) object "vertical_uncertainty"
  let vertical_uncertainty := t'9
  let t'10 ← (Gen.projections.models.defmodel.req_object (α := α)) object "spatial_model"
  let t'11 ← (Gen.projections.models.defmodel.SpatialModel.parse (α := α)) t'10
  let spatial_model := t'11
  let t'12 ← (Gen.projections.models.defmodel.req_object (α := α)) object "time_function"
  let t'13 ← (Gen.projections.models.defmodel.TimeFunction.parse (α := α)) t'12
  let time_function := t'13
  return ({ description := description, displacement := displacement, uncertainty_type := uncertainty_type, horizontal_uncertainty := horizontal_uncertainty, vertical_uncertainty := vertical_uncertainty, extent := extent, spatial_model := spatial_model, time_function := time_function } : (Gen.projections.models.defmodel.Component α))

@[nospecialize] def Gen.projections.models.defmodel.MasterFile.parse {α : Type} [Num α] (text : String) : (Except Gen.projections.models.defmodel.DefmodelError (Gen.projections.models.defmodel.MasterFile α)) := do
  let t'1 ← Rs.okOr ((Gen.projections.models.json.parse (α := α)) text) (Gen.projections.models.defmodel.DefmodelError.Parsing "Invalid JSON")
  let root := t'1
  let t'2 ← Rs.okOr (Gen.projections.models.json.Value.as_object (α := α) root) (Gen.projections.models.defmodel.DefmodelError.Parsing "Not an object")
  let object := t'2
  let t'3 ← (Gen.projections.models.defmodel.req_string (α := α)) object "file_type"
  let file_type := t'3
  let t'4 ← (Gen.projections.models.defmodel.req_string (α := α)) object "format_version"
  let format_version := t'4
  let t'5 ← (Gen.projections.models.defmodel.opt_string (α := α)) object "name"
  let name := t'5
  let t'6 ← (Gen.projections.models.defmodel.opt_string (α := α)) object "version"
  let version := t'6
  let t'7 ← (Gen.projections.models.defmodel.opt_string (α := α)) object "license"
  let license := t'7
  let t'8 ← (Gen.projections.models.defmodel.opt_string (α := α)) object "description"
  let description := t'8
  let t'9 ← (Gen.projections.models.defmodel.opt_string (α := α)) object "publication_date"
  let publication_date := t'9
  let mut t'10 : Gen.projections.models.defmodel.Authority := default
  match Rs.mapGet object "authority" with
  | none =>
    t'10 := (default : Gen.projections.models.defmodel.Authority)
  | some value =>
    let t'11 ← Rs.okOr (Gen.projections.models.json.Value.as_object (α := α) value) (Gen.projections.models.defmodel.DefmodelError.Parsing "authority is not a object")
    let authority := t'11
    let t'12 ← (Gen.projections.models.defmodel.opt_string (α := α)) authority "name"
    let t'13 ← (Gen.projections.models.defmodel.opt_string (α := α)) authority "url"
    let t'14 ← (Gen.projections.models.defmodel.opt_string (α := α)) authority "address"
    let t'15 ← (Gen.projections.models.defmodel.opt_string (α := α)) authority "email"
    t'10 := ({ name := t'12, url := t'13, address := t'14, email := t'15 } : Gen.projections.models.defmodel.Authority)
  let authority := t'10
  let mut links : (Array Gen.projections.models.defmodel.Link) := #[]
  match Rs.mapGet object "links" with
  | some value =>
    let t'16 ← Rs.okOr (Gen.projections.models.json.Value.as_array (α := α) value) (Gen.projections.models.defmodel.DefmodelError.Parsing "links is not an array")
    let items := t'16
    for item in items do
      let t'17 ← Rs.okOr (Gen.projections.models.json.Value.as_object (α := α) item) (Gen.projections.models.defmodel.DefmodelError.Parsing "links[] item is not an object")
      let link := t'17
      let t'18 ← (Gen.projections.models.defmodel.opt_string (α := α)) link "href"
      let t'19 ← (Gen.projections.models.defmodel.opt_string (α := α)) link "rel"
      let t'20 ← (Gen.projections.models.defmodel.opt_string (α := α)) link "type"
      let t'21 ← (Gen.projections.models.defmodel.opt_string (α := α)) link "title"
      links := links.push ({ href := t'18, rel := t'19, type_ := t'20, title := t'21 } : Gen.projections.models.defmodel.Link)
  | _ =>
    pure ()
  let t'22 ← (Gen.projections.models.defmodel.req_string (α := α)) object "source_crs"
  let source_crs := t'22
  let t'23 ← (Gen.projections.models.defmodel.req_string (α := α)) object "target_crs"
  let target_crs := t'23
  let t'24 ← (Gen.projections.models.defmodel.req_string (α := α)) object "definition_crs"
  let definition_crs := t'24
  if source_crs ≠ definition_crs then
    return (← ((Gen.projections.models.defmodel.parsing (α := α)) "source_crs != definition_crs not currently supported" : (Except Gen.projections.models.defmodel.DefmodelError (Gen.projections.models.defmodel.MasterFile α))))
  let t'25 ← (Gen.projections.models.defmodel.opt_string (α := α)) object "reference_epoch"
  let reference_epoch := t'25
  let t'26 ← (Gen.projections.models.defmodel.opt_string (α := α)) object "uncertainty_reference_epoch"
  let uncertainty_reference_epoch := t'26
  let t'27 ← (Gen.projections.models.defmodel.opt_string (α := α)) object "horizontal_offset_unit"
  let horizontal_offset_unit := t'27
  if ((¬ (horizontal_offset_unit.isEmpty = true)) ∧ (horizontal_offset_unit ≠ "metre")) ∧ (horizontal_offset_unit ≠ "degree") then
    return (← ((Gen.projections.models.defmodel.parsing (α := α)) "Unsupported value for horizontal_offset_unit" : (Except Gen.projections.models.defmodel.DefmodelError (Gen.projections.models.defmodel.MasterFile α))))
  let t'28 ← (Gen.projections.models.defmodel.opt_string (α := α)) object "vertical_offset_unit"
  let vertical_offset_unit := t'28
  if (¬ (vertical_offset_unit.isEmpty = true)) ∧ (vertical_offset_unit ≠ "metre") then
    return (← ((Gen.projections.models.defmodel.parsing (α := α)) "Unsupported value for vertical_offset_unit" : (Except Gen.projections.models.defmodel.DefmodelError (Gen.projections.models.defmodel.MasterFile α))))
  let t'29 ← (Gen.projections.models.defmodel.opt_string (α := α)) object "horizontal_uncertainty_type"
  let horizontal_uncertainty_type := t'29
  let t'30 ← (Gen.projections.models.defmodel.opt_string (α := α)) object "horizontal_uncertainty_unit"
  let horizontal_uncertainty_unit := t'30
  let t'31 ← (Gen.projections.models.defmodel.opt_string (α := α)) object "vertical_uncertainty_type"
  let vertical_uncertainty_type := t'31
  let t'32 ← (Gen.projections.models.defmodel.opt_string (α := α)) object "vertical_uncertainty_unit"
  let vertical_uncertainty_unit := t'32
  let t'33 ← (Gen.projections.models.defmodel.opt_string (α := α)) object "horizontal_offset_method"
  let horizontal_offset_method := t'33
  if ((¬ (horizontal_offset_method.isEmpty = true)) ∧ (horizontal_offset_method ≠ "addition")) ∧ (horizontal_offset_method ≠ "geocentric") then
    return (← ((Gen.projections.models.defmodel.parsing (α := α)) "Unsupported value for horizontal_offset_method" : (Except Gen.projections.models.defmodel.DefmodelError (Gen.projections.models.defmodel.MasterFile α))))
  let t'34 ← (Gen.projections.models.defmodel.req_object (α := α)) object "extent"
  let t'35 ← (Gen.projections.models.defmodel.SpatialExtent.parse (α := α)) t'34
  let extent := t'35
  let t'36 ← (Gen.projections.models.defmodel.req_object (α := α)) object "time_extent"
  let time := t'36
  let t'37 ← (Gen.projections.models.defmodel.req_string (α := α)) time "first"
  let t'38 ← (Gen.projections.models.defmodel.Epoch.parse (α := α)) t'37
  let t'39 ← (Gen.projections.models.defmodel.req_string (α := α)) time "last"
  let t'40 ← (Gen.projections.models.defmodel.Epoch.parse (α := α)) t'39
  let time_extent := ({ first := t'38, last := t'40 } : (Gen.projections.models.defmodel.TimeExtent α))
  let mut components : (Array (Gen.projections.models.defmodel.Component α)) := #[]
  let t'41 ← (Gen.projections.models.defmodel.req_array (α := α)) object "components"
  for item in t'41 do
    let t'42 ← (Gen.projections.models.defmodel.Component.parse (α := α)) item
    let component := t'42
    let displacement := component.displacement
    if (match displacement with | Gen.projections.models.defmodel.Displacement.Horizontal | Gen.projections.models.defmodel.Displacement.ThreeD => true | _ => false) = true then
      if horizontal_offset_unit.isEmpty = true then
        return (← ((Gen.projections.models.defmodel.parsing (α := α)) "horizontal_offset_unit should be defined as there is a component with displacement_type = horizontal/3d" : (Except Gen.projections.models.defmodel.DefmodelError (Gen.projections.models.defmodel.MasterFile α))))
      if horizontal_offset_method.isEmpty = true then
        return (← ((Gen.projections.models.defmodel.parsing (α := α)) "horizontal_offset_method should be defined as there is a component with displacement_type = horizontal/3d" : (Except Gen.projections.models.defmodel.DefmodelError (Gen.projections.models.defmodel.MasterFile α))))
    if ((match displacement with | Gen.projections.models.defmodel.Displacement.Vertical | Gen.projections.models.defmodel.Displacement.ThreeD => true | _ => false) = true) ∧ (vertical_offset_unit.isEmpty = true) then
      return (← ((Gen.projections.models.defmodel.parsing (α := α)) "vertical_offset_unit should be defined as there is a component with displacement_type = vertical/3d" : (Except Gen.projections.models.defmodel.DefmodelError (Gen.projections.models.defmodel.MasterFile α))))
    if (horizontal_offset_unit = "degree") ∧ (component.spatial_model.interpolation_method ≠ "bilinear") then
      return (← ((Gen.projections.models.defmodel.parsing (α := α)) "horizontal_offset_unit = degree can only be used with interpolation_method = bilinear" : (Except Gen.projections.models.defmodel.DefmodelError (Gen.projections.models.defmodel.MasterFile α))))
    components := components.push component
  if (horizontal_offset_unit = "degree") ∧ (horizontal_offset_method ≠ "addition") then
    return (← ((Gen.projections.models.defmodel.parsing (α := α)) "horizontal_offset_unit = degree can only be used with horizontal_offset_method = addition" : (Except Gen.projections.models.defmodel.DefmodelError (Gen.projections.models.defmodel.MasterFile α))))
  return ({ file_type := file_type, format_version := format_version, name := name, version := version, license := license, description := description, publication_date := publication_date, authority := authority, links := links, source_crs := source_crs, target_crs := target_crs, definition_crs := definition_crs, reference_epoch := reference_epoch, uncertainty_reference_epoch := uncertainty_reference_epoch, horizontal_offset_unit := horizontal_offset_unit, vertical_offset_unit := vertical_offset_unit, horizontal_uncertainty_type := horizontal_uncertainty_type, horizontal_uncertainty_unit := horizontal_uncertainty_unit, vertical_uncertainty_type := vertical_uncertainty_type, vertical_uncertainty_unit := vertical_uncertainty_unit, horizontal_offset_method := horizontal_offset_method, extent := extent, time_extent := time_extent, components := components } : (Gen.projections.models.defmodel.MasterFile α))

structure Gen.projections.models.defmodel.Model (α : Type) where
  geographic : Bool
  a : α
  es : α
  evaluator : (Gen.projections.models.defmodel.Evaluator α)
deriving Inhabited

@[nospecialize] def Gen.projections.models.defmodel.Model.distance_ellipsoid {α : Type} [Num α] (self : (Gen.projections.models.defmodel.Model α)) : (α × α) :=
  (self.a, self.es)

structure Gen.projections.models.defmodel.Cell (α : Type) where
  c00 : (α × α × α)
  c10 : (α × α × α)
  c01 : (α × α × α)
  c11 : (α × α × α)
deriving Inhabited

structure Gen.projections.models.defmodel.Weights (α : Type) where
  m00 : α
  m10 : α
  m01 : α
  m11 : α
deriving Inhabited

@[nospecialize] def Gen.projections.models.defmodel.Cell.first {α : Type} [Num α] (self : (Gen.projections.models.defmodel.Cell α)) (w : (Gen.projections.models.defmodel.Weights α)) : α :=
  (((self.c00.1 * w.m00) + (self.c01.1 * w.m01)) + (self.c10.1 * w.m10)) + (self.c11.1 * w.m11)

@[nospecialize] def Gen.projections.models.defmodel.Cell.read {α : Type} [Num α] (p'0 : (Int × Int × Int × Int)) (value : (Int → Int → (Option (α × α × α)))) : (Option (Gen.projections.models.defmodel.Cell α)) := do
  let (ix0, iy0, ix1, iy1) := p'0
  let t'1 ← value ix0 iy0
  let t'2 ← value ix1 iy0
  let t'3 ← value ix0 iy1
  let t'4 ← value ix1 iy1
  some ({ c00 := t'1, c10 := t'2, c01 := t'3, c11 := t'4 } : (Gen.projections.models.defmodel.Cell α))

@[nospecialize] def Gen.projections.models.defmodel.Cell.second {α : Type} [Num α] (self : (Gen.projections.models.defmodel.Cell α)) (w : (Gen.projections.models.defmodel.Weights α)) : α :=
  (((self.c00.2.1 * w.m00) + (self.c01.2.1 * w.m01)) + (self.c10.2.1 * w.m10)) + (self.c11.2.1 * w.m11)

@[nospecialize] def Gen.projections.models.defmodel.Cell.third {α : Type} [Num α] (self : (Gen.projections.models.defmodel.Cell α)) (w : (Gen.projections.models.defmodel.Weights α)) : α :=
  (((self.c00.2.2 * w.m00) + (self.c01.2.2 * w.m01)) + (self.c10.2.2 * w.m10)) + (self.c11.2.2 * w.m11)

@[nospecialize] def Gen.projections.models.defmodel.DEG_TO_RAD {α : Type} [Num α] : α :=
  (Num.pi : α) / (180.0 : α)

@[nospecialize] def Gen.projections.models.defmodel.MAX_WRAPPED_LONGITUDE {α : Type} [Num α] : α :=
  (1.0e4 : α)

inductive Gen.projections.models.defmodel.Pass where
  | Forward
  | Inverse
deriving Inhabited, Repr, DecidableEq
def Gen.projections.models.defmodel.Pass.toIdx : Gen.projections.models.defmodel.Pass → Int
  | .Forward => 0
  | .Inverse => 1

structure Gen.projections.models.defmodel.Bounds (α : Type) where
  minx : α
  miny : α
  maxx : α
  maxy : α
deriving Inhabited

@[nospecialize] def Gen.projections.models.defmodel.SpatialExtent.normalized {α : Type} [Num α] (self : (Gen.projections.models.defmodel.SpatialExtent α)) (geographic : Bool) : (Gen.projections.models.defmodel.Bounds α) :=
  (let scale := if geographic = true then (Gen.projections.models.defmodel.DEG_TO_RAD (α := α) : α) else (1.0 : α); ({ minx := self.minx * scale, miny := self.miny * scale, maxx := self.maxx * scale, maxy := self.maxy * scale } : (Gen.projections.models.defmodel.Bounds α)))

@[nospecialize] def Gen.projections.models.defmodel.piecewise {α : Type} [Num α] (before : Gen.projections.models.defmodel.Bound) (after : Gen.projections.models.defmodel.Bound) (model : (Array (Gen.projections.models.defmodel.EpochScaleFactor α))) (time : α) : α := Id.run do
  let row := fun (index : Int) => ((Rs.idx model index).epoch.decimal_year, (Rs.idx model index).scale_factor)
  if model.isEmpty = true then
    return (0.0 : α)
  let (t1, f1) := row (0 : Int)
  if time < t1 then
    match before with
    | Gen.projections.models.defmodel.Bound.Zero =>
      return (0.0 : α)
    | Gen.projections.models.defmodel.Bound.Constant =>
      return f1
    | Gen.projections.models.defmodel.Bound.Linear =>
      if (Int.ofNat model.size) = (1 : Int) then
        return f1
      let (t2, f2) := row (1 : Int)
      if Num.eq t1 t2 then
        return f1
      else
        return ((f1 * (t2 - time)) + (f2 * (time - t1))) / (t2 - t1)
  for index in Rs.rangeI (1 : Int) (Int.ofNat model.size) do
    let (t_next, f_next) := row index
    if time < t_next then
      let (t_prev, f_prev) := row (index - (1 : Int))
      return ((f_prev * (t_next - time)) + (f_next * (time - t_prev))) / (t_next - t_prev)
  let (t_last, f_last) := row ((Int.ofNat model.size) - (1 : Int))
  match after with
  | Gen.projections.models.defmodel.Bound.Zero =>
    return (0.0 : α)
  | Gen.projections.models.defmodel.Bound.Constant =>
    return f_last
  | Gen.projections.models.defmodel.Bound.Linear =>
    if (Int.ofNat model.size) = (1 : Int) then
      return f_last
    let (t_prev, f_prev) := row ((Int.ofNat model.size) - (2 : Int))
    if Num.eq t_prev t_last then
      return f_last
    else
      return ((f_prev * (t_last - time)) + (f_last * (time - t_prev))) / (t_last - t_prev)

@[nospecialize] def Gen.projections.models.defmodel.TimeFunction.evaluate_at {α : Type} [Num α] (self : (Gen.projections.models.defmodel.TimeFunction α)) (decimal_year : α) : α := Id.run do
  match self with
  | Gen.projections.models.defmodel.TimeFunction.Constant =>
    return (1.0 : α)
  | Gen.projections.models.defmodel.TimeFunction.Velocity reference_epoch =>
    return decimal_year - reference_epoch.decimal_year
  | Gen.projections.models.defmodel.TimeFunction.Step step_epoch =>
    if decimal_year < step_epoch.decimal_year then
      return (0.0 : α)
    else
      return (1.0 : α)
  | Gen.projections.models.defmodel.TimeFunction.ReverseStep step_epoch =>
    if decimal_year < step_epoch.decimal_year then
      return (-1.0 : α)
    else
      return (0.0 : α)
  | Gen.projections.models.defmodel.TimeFunction.Piecewise before_first after_last model =>
    return (Gen.projections.models.defmodel.piecewise (α := α)) before_first after_last model decimal_year
  | Gen.projections.models.defmodel.TimeFunction.Exponential reference_epoch end_epoch relaxation_constant before_scale_factor initial_scale_factor final_scale_factor =>
    let t0 := reference_epoch.decimal_year
    if decimal_year < t0 then
      return before_scale_factor
    let t := match end_epoch with | some end' => Num.min decimal_year end'.decimal_year | none => decimal_year
    return initial_scale_factor + ((final_scale_factor - initial_scale_factor) * ((1.0 : α) - (Num.exp ((-(t - t0)) / relaxation_constant))))

@[nospecialize] def Gen.projections.models.defmodel.bbox_check {α : Type} [Num α] (x : α) (y : α) (pass : Gen.projections.models.defmodel.Pass) (bounds : (Gen.projections.models.defmodel.Bounds α)) (eps : α) (margin : α) : (Bool × α × α) := Id.run do
  let mut x := x
  let mut y := y
  let { minx := minx, miny := miny, maxx := maxx, maxy := maxy } := bounds
  if (((x ≥ (minx - eps)) ∧ (x ≤ (maxx + eps))) ∧ (y ≥ (miny - eps))) ∧ (y ≤ (maxy + eps)) then
    return (true, x, y)
  if pass = Gen.projections.models.defmodel.Pass.Forward then
    return (false, x, y)
  let mut t'1 : Bool := default
  if (x ≥ (minx - eps)) ∧ (x ≤ (maxx + eps)) then
    t'1 := true
  else
    if (x > (minx - margin)) ∧ (x < minx) then
      x := minx
      t'1 := true
    else
      if (x < (maxx + margin)) ∧ (x > maxx) then
        x := maxx
        t'1 := true
      else
        t'1 := false
  let x_ok := t'1
  let mut t'2 : Bool := default
  if (y ≥ (miny - eps)) ∧ (y ≤ (maxy + eps)) then
    t'2 := true
  else
    if (y > (miny - margin)) ∧ (y < miny) then
      y := miny
      t'2 := true
    else
      if (y < (maxy + margin)) ∧ (y > maxy) then
        y := maxy
        t'2 := true
      else
        t'2 := false
  let y_ok := t'2
  return (x_ok && y_ok, x, y)

@[nospecialize] def Gen.projections.models.defmodel.dim {α : Type} [Num α] (value : Int) : α :=
  (Num.ofInt value : α)

@[nospecialize] def Gen.projections.models.defmodel.east_north_to_lonlat {α : Type} [Num α] (cosphi : α) (de : α) (dn : α) (a : α) (b : α) (es : α) : (α × α) :=
  (let one_minus_x := es * ((1.0 : α) - (cosphi * cosphi)); let x := (1.0 : α) - one_minus_x; let sqrt_x := Num.sqrt x; let dlam := (de * sqrt_x) / (a * cosphi); let dphi := (((dn * a) * sqrt_x) * x) / (b * b); (dlam, dphi))

@[nospecialize] def Gen.projections.models.defmodel.enu {α : Type} [Num α] (sinlam : α) (coslam : α) (sinphi : α) (cosphi : α) (de : α) (dn : α) : (α × α × α) :=
  (let north_sin := dn * sinphi; (((-de) * sinlam) - (north_sin * coslam), (de * coslam) - (north_sin * sinlam), dn * cosphi))

@[nospecialize] def Gen.projections.models.defmodel.geocentric_cell {α : Type} [Num α] (grid : (Gen.projections.models.defmodel.Grid α)) (iy0 : Int) (cell : (Gen.projections.models.defmodel.Cell α)) (w : (Gen.projections.models.defmodel.Weights α)) : (α × α × α) :=
  (let y0 := grid.min_y + (((Gen.projections.models.defmodel.dim (α := α)) iy0) * grid.res_y); let sinphi0 := Num.sin y0; let cosphi0 := Num.cos y0; let sin_res := Num.sin grid.res_y; let cos_res := Num.cos grid.res_y; let sinphi1 := (sinphi0 * cos_res) + (cosphi0 * sin_res); let cosphi1 := (cosphi0 * cos_res) - (sinphi0 * sin_res); let sin_half := Num.sin (grid.res_x / (2.0 : α)); let cos_half := Num.cos (grid.res_x / (2.0 : α)); let corner := fun (sinlam : α) (coslam : α) (sinphi : α) (cosphi : α) (value : (α × α × α)) => (Gen.projections.models.defmodel.enu (α := α)) sinlam coslam sinphi cosphi value.1 value.2.1; let c00 := corner (-sin_half) cos_half sinphi0 cosphi0 cell.c00; let c01 := corner (-sin_half) cos_half sinphi1 cosphi1 cell.c01; let c10 := corner sin_half cos_half sinphi0 cosphi0 cell.c10; let c11 := corner sin_half cos_half sinphi1 cosphi1 cell.c11; ((((w.m00 * c00.1) + (w.m01 * c01.1)) + (w.m10 * c10.1)) + (w.m11 * c11.1), (((w.m00 * c00.2.1) + (w.m01 * c01.2.1)) + (w.m10 * c10.2.1)) + (w.m11 * c11.2.1), (((w.m00 * c00.2.2) + (w.m01 * c01.2.2)) + (w.m10 * c10.2.2)) + (w.m11 * c11.2.2)))

@[nospecialize] def Gen.projections.models.defmodel.geocentric_to_geodetic {α : Type} [Num α] (x : α) (y : α) (z : α) (a : α) (es : α) : (α × α) := Id.run do
  let lam := Num.atan2 y x
  let p := Num.hypot x y
  let mut phi := Num.atan2 z (p * ((1.0 : α) - es))
  for _ in Rs.rangeI (0 : Int) (30 : Int) do
    let sinphi := Num.sin phi
    let n := a / (Num.sqrt ((1.0 : α) - ((es * sinphi) * sinphi)))
    let next := Num.atan2 (z + ((es * n) * sinphi)) p
    let converged := decide ((Num.abs (next - phi)) < (1.0e-15 : α))
    phi := next
    if converged = true then
      break
  return (lam, phi)

@[nospecialize] def Gen.projections.models.defmodel.geodetic_to_geocentric {α : Type} [Num α] (lam : α) (phi : α) (a : α) (es : α) : (α × α × α) :=
  (let sinphi := Num.sin phi; let n := a / (Num.sqrt ((1.0 : α) - ((es * sinphi) * sinphi))); ((n * (Num.cos phi)) * (Num.cos lam), (n * (Num.cos phi)) * (Num.sin lam), (n * ((1.0 : α) - es)) * sinphi))

@[nospecialize] def Gen.projections.models.defmodel.trunc_nonneg {α : Type} [Num α] (value : α) : Int :=
  (let truncated := Rs.satInt (-(2 ^ 31)) (2 ^ 31 - 1) value; if truncated ≤ (0 : Int) then (0 : Int) else (Rs.wrapU 64 truncated))

@[nospecialize] def Gen.projections.models.defmodel.Evaluator.forward {α : Type} [Num α] (self : (Gen.projections.models.defmodel.Evaluator α)) (x_in : α) (y_in : α) (z_in : α) (t : α) (pass : Gen.projections.models.defmodel.Pass) : (Option (Array α)) := do
  let eps := if self.geographic = true then (1.0e-10 : α) else (1.0e-5 : α)
  let (x, y) := (x_in, y_in)
  let mut x := x
  let mut y := y
  let model_bounds := Gen.projections.models.defmodel.SpatialExtent.normalized (α := α) self.model.extent self.geographic
  if self.geographic = true then
    if ((¬ ((Num.abs x) ≤ (Gen.projections.models.defmodel.MAX_WRAPPED_LONGITUDE (α := α) : α))) ∨ (model_bounds.minx > (Gen.projections.models.defmodel.MAX_WRAPPED_LONGITUDE (α := α) : α))) ∨ (model_bounds.maxx < (-(Gen.projections.models.defmodel.MAX_WRAPPED_LONGITUDE (α := α) : α))) then
      return (← none)
    for _ in [0:Rs.loopFuel] do
      if ¬ (x < (model_bounds.minx - eps)) then break
      x := x + ((2.0 : α) * (Num.pi : α))
    for _ in [0:Rs.loopFuel] do
      if ¬ (x > (model_bounds.maxx + eps)) then break
      x := x - ((2.0 : α) * (Num.pi : α))
  let margin := if self.geographic = true then ((0.1 : α) * (Gen.projections.models.defmodel.DEG_TO_RAD (α := α) : α)) else (10000.0 : α)
  let (t'1, t'2, t'3) := Gen.projections.models.defmodel.bbox_check (α := α) x y pass model_bounds eps margin
  x := t'2
  y := t'3
  if ¬ (t'1 = true) then
    return (← none)
  let time := self.model.time_extent
  if (t < time.first.decimal_year) ∨ (t > time.last.decimal_year) then
    return (← none)
  let (sinphi, cosphi) := (Num.sin y, Num.cos y)
  let (dlam, dphi, de, dn, dz) := ((0.0 : α), (0.0 : α), (0.0 : α), (0.0 : α), (0.0 : α))
  let mut dlam := dlam
  let mut dphi := dphi
  let mut de := de
  let mut dn := dn
  let mut dz := dz
  for (component, slot) in self.model.components.zip self.slots do
    let some grid_set := slot.grid_set
      | continue
    let bounds := Gen.projections.models.defmodel.SpatialExtent.normalized (α := α) component.extent self.geographic
    let (x_grid, y_grid) := (x, y)
    let mut x_grid := x_grid
    let mut y_grid := y_grid
    let (t'5, t'6, t'7) := Gen.projections.models.defmodel.bbox_check (α := α) x_grid y_grid pass bounds eps (0.0 : α)
    x_grid := t'6
    y_grid := t'7
    if ¬ (t'5 = true) then
      continue
    x_grid := Num.min (Num.max x_grid bounds.minx) bounds.maxx
    y_grid := Num.min (Num.max y_grid bounds.miny) bounds.maxy
    let factor := Gen.projections.models.defmodel.TimeFunction.evaluate_at (α := α) component.time_function t
    if Num.eq factor (0.0 : α) then
      continue
    let some grid := grid_set.grid_at x_grid y_grid
      | continue
    if (grid.width < (2 : Int)) ∨ (grid.height < (2 : Int)) then
      return (← none)
    let ix_d := (x_grid - grid.min_x) / grid.res_x
    let iy_d := (y_grid - grid.min_y) / grid.res_y
    if (((ix_d < (-eps)) ∨ (iy_d < (-eps))) ∨ ((ix_d + (1.0 : α)) ≥ (((Gen.projections.models.defmodel.dim (α := α)) grid.width) + eps))) ∨ ((iy_d + (1.0 : α)) ≥ (((Gen.projections.models.defmodel.dim (α := α)) grid.height) + eps)) then
      continue
    let ix0 := Rs.imin ((Gen.projections.models.defmodel.trunc_nonneg (α := α)) ix_d) (grid.width - (2 : Int))
    let iy0 := Rs.imin ((Gen.projections.models.defmodel.trunc_nonneg (α := α)) iy_d) (grid.height - (2 : Int))
    let (ix1, iy1) := (ix0 + (1 : Int), iy0 + (1 : Int))
    let frct_x := ix_d - ((Gen.projections.models.defmodel.dim (α := α)) ix0)
    let frct_y := iy_d - ((Gen.projections.models.defmodel.dim (α := α)) iy0)
    let (one_minus_x, one_minus_y) := ((1.0 : α) - frct_x, (1.0 : α) - frct_y)
    let w := ({ m00 := one_minus_x * one_minus_y, m10 := frct_x * one_minus_y, m01 := one_minus_x * frct_y, m11 := frct_x * frct_y } : (Gen.projections.models.defmodel.Weights α))
    let nodes := (ix0, iy0, ix1, iy1)
    let displacement := component.displacement
    if displacement = Gen.projections.models.defmodel.Displacement.Vertical then
      let t'8 ← (Gen.projections.models.defmodel.Cell.read (α := α)) nodes (fun (ix : Int) (iy : Int) => Option.map (fun (z : α) => (z, (0.0 : α), (0.0 : α))) (grid.z_offset ix iy))
      let z := t'8
      dz := dz + (factor * (Gen.projections.models.defmodel.Cell.first (α := α) z w))
    else
      if self.horizontal_degree = true then
        let t'9 ← (Gen.projections.models.defmodel.Cell.read (α := α)) nodes (fun (ix : Int) (iy : Int) => if displacement = Gen.projections.models.defmodel.Displacement.ThreeD then (grid.long_lat_z_offset ix iy) else (Option.map (fun ((lam, phi) : (α × α)) => (lam, phi, (0.0 : α))) (grid.long_lat_offset ix iy)))
        let cell := t'9
        if displacement = Gen.projections.models.defmodel.Displacement.ThreeD then
          dz := dz + (factor * (Gen.projections.models.defmodel.Cell.third (α := α) cell w))
        dlam := dlam + (factor * (Gen.projections.models.defmodel.Cell.first (α := α) cell w))
        dphi := dphi + (factor * (Gen.projections.models.defmodel.Cell.second (α := α) cell w))
      else
        let t'10 ← (Gen.projections.models.defmodel.Cell.read (α := α)) nodes (fun (ix : Int) (iy : Int) => if displacement = Gen.projections.models.defmodel.Displacement.ThreeD then (grid.easting_northing_z_offset ix iy) else (Option.map (fun ((e, n) : (α × α)) => (e, n, (0.0 : α))) (grid.easting_northing_offset ix iy)))
        let cell := t'10
        if displacement = Gen.projections.models.defmodel.Displacement.ThreeD then
          dz := dz + (factor * (Gen.projections.models.defmodel.Cell.third (α := α) cell w))
        if slot.bilinear = true then
          de := de + (factor * (Gen.projections.models.defmodel.Cell.first (α := α) cell w))
          dn := dn + (factor * (Gen.projections.models.defmodel.Cell.second (α := α) cell w))
        else
          let (d_x, d_y, d_z) := (Gen.projections.models.defmodel.geocentric_cell (α := α)) grid iy0 cell w
          let lam := (frct_x - (0.5 : α)) * grid.res_x
          let small := decide (grid.res_x < (Gen.projections.models.defmodel.DEG_TO_RAD (α := α) : α))
          let (sinlam, coslam) := if small = true then (lam * ((1.0 : α) - (((1.0 : α) / (6.0 : α)) * (lam * lam))), (1.0 : α) - ((0.5 : α) * (lam * lam))) else (Num.sin lam, Num.cos lam)
          de := de + (factor * (((-d_x) * sinlam) + (d_y * coslam)))
          dn := dn + (factor * (((((-d_x) * coslam) - (d_y * sinlam)) * sinphi) + (d_z * cosphi)))
  let mut x_out := x_in
  let mut y_out := y_in
  if self.horizontal_degree = true then
    x_out := x_out + dlam
    y_out := y_out + dphi
  else
    if (self.addition = true) ∧ (¬ (self.geographic = true)) then
      x_out := x_out + de
      y_out := y_out + dn
    else
      if self.addition = true then
        let (dlam'11, dphi'12) := (Gen.projections.models.defmodel.east_north_to_lonlat (α := α)) cosphi de dn self.a self.b self.es
        x_out := x_out + dlam'11
        y_out := y_out + dphi'12
      else
        let (sinlam, coslam) := (Num.sin x, Num.cos x)
        let dnsinphi := dn * sinphi
        let d_x := ((-de) * sinlam) - (dnsinphi * coslam)
        let d_y := (de * coslam) - (dnsinphi * sinlam)
        let d_z := dn * cosphi
        let (gx, gy, gz) := (Gen.projections.models.defmodel.geodetic_to_geocentric (α := α)) x y self.a self.es
        let (lam, phi) := (Gen.projections.models.defmodel.geocentric_to_geodetic (α := α)) (gx + d_x) (gy + d_y) (gz + d_z) self.a self.es
        x_out := lam
        y_out := phi
  some #[x_out, y_out, z_in + dz]

@[nospecialize] def Gen.projections.models.defmodel.Evaluator.evaluate {α : Type} [Num α] (self : (Gen.projections.models.defmodel.Evaluator α)) (x : α) (y : α) (z : α) (t : α) : (Option (Array α)) :=
  Gen.projections.models.defmodel.Evaluator.forward (α := α) self x y z t Gen.projections.models.defmodel.Pass.Forward

@[nospecialize] def Gen.projections.models.defmodel.Evaluator.evaluate_inverse {α : Type} [Num α] (self : (Gen.projections.models.defmodel.Evaluator α)) (x : α) (y : α) (z : α) (t : α) : (Option (Array α)) := do
  let (x_out, y_out, z_out) := (x, y, z)
  let mut x_out := x_out
  let mut y_out := y_out
  let mut z_out := z_out
  for _ in Rs.rangeI (0 : Int) (10 : Int) do
    let t'1 ← Gen.projections.models.defmodel.Evaluator.forward (α := α) self x_out y_out z_out t Gen.projections.models.defmodel.Pass.Inverse
    let t'2 := t'1
    let x_new := Rs.idx t'2 0
    let y_new := Rs.idx t'2 1
    let z_new := Rs.idx t'2 2
    let dx := x_new - x
    let dy := y_new - y
    let dz := z_new - z
    x_out := x_out - dx
    y_out := y_out - dy
    z_out := z_out - dz
    if ((Num.max (Num.abs dx) (Num.abs dy)) < (1.0e-12 : α)) ∧ ((Num.abs dz) < (1.0e-3 : α)) then
      return (← some #[x_out, y_out, z_out])
  none

@[nospecialize] def Gen.projections.models.defmodel.keys {α : Type} [Num α] : (Array String) :=
  #["model"]

@[nospecialize] def Gen.projections.models.defmodel.Bound.as_str {α : Type} [Num α] (self : Gen.projections.models.defmodel.Bound) : String :=
  match self with | Gen.projections.models.defmodel.Bound.Zero => "zero" | Gen.projections.models.defmodel.Bound.Constant => "constant" | Gen.projections.models.defmodel.Bound.Linear => "linear"

@[nospecialize] def Gen.projections.models.defmodel.SpatialExtent.beq {α : Type} [Num α] (a b : (Gen.projections.models.defmodel.SpatialExtent α)) : Bool :=
  (decide (Num.eq a.minx b.minx)) && (decide (Num.eq a.miny b.miny)) && (decide (Num.eq a.maxx b.maxx)) && (decide (Num.eq a.maxy b.maxy))

@[nospecialize] def Gen.projections.models.defmodel.Epoch.beq {α : Type} [Num α] (a b : (Gen.projections.models.defmodel.Epoch α)) : Bool :=
  (decide (a.text = b.text)) && (decide (Num.eq a.decimal_year b.decimal_year))

@[nospecialize] def Gen.projections.models.defmodel.EpochScaleFactor.beq {α : Type} [Num α] (a b : (Gen.projections.models.defmodel.EpochScaleFactor α)) : Bool :=
  (Gen.projections.models.defmodel.Epoch.beq (α := α) a.epoch b.epoch) && (decide (Num.eq a.scale_factor b.scale_factor))

@[nospecialize] def Gen.projections.models.defmodel.TimeFunction.beq {α : Type} [Num α] (a b : (Gen.projections.models.defmodel.TimeFunction α)) : Bool :=
  match a, b with
  | .Constant , .Constant  => true
  | .Velocity x0, .Velocity y0 => (Gen.projections.models.defmodel.Epoch.beq (α := α) x0 y0)
  | .Step x0, .Step y0 => (Gen.projections.models.defmodel.Epoch.beq (α := α) x0 y0)
  | .ReverseStep x0, .ReverseStep y0 => (Gen.projections.models.defmodel.Epoch.beq (α := α) x0 y0)
  | .Piecewise x0 x1 x2, .Piecewise y0 y1 y2 => (decide (x0 = y0)) && (decide (x1 = y1)) && (x2.size == y2.size && (x2.zip y2).all fun x => (Gen.projections.models.defmodel.EpochScaleFactor.beq (α := α) x.1 x.2))
  | .Exponential x0 x1 x2 x3 x4 x5, .Exponential y0 y1 y2 y3 y4 y5 => (Gen.projections.models.defmodel.Epoch.beq (α := α) x0 y0) && (match x1, y1 with | some x, some y => (Gen.projections.models.defmodel.Epoch.beq (α := α) x y) | none, none => true | _, _ => false) && (decide (Num.eq x2 y2)) && (decide (Num.eq x3 y3)) && (decide (Num.eq x4 y4)) && (decide (Num.eq x5 y5))
  | _, _ => false

@[nospecialize] def Gen.projections.models.defmodel.Component.beq {α : Type} [Num α] (a b : (Gen.projections.models.defmodel.Component α)) : Bool :=
  (decide (a.description = b.description)) && (decide (a.displacement = b.displacement)) && (decide (a.uncertainty_type = b.uncertainty_type)) && (decide (Num.eq a.horizontal_uncertainty b.horizontal_uncertainty)) && (decide (Num.eq a.vertical_uncertainty b.vertical_uncertainty)) && (Gen.projections.models.defmodel.SpatialExtent.beq (α := α) a.extent b.extent) && (decide (a.spatial_model = b.spatial_model)) && (Gen.projections.models.defmodel.TimeFunction.beq (α := α) a.time_function b.time_function)

@[nospecialize] def Gen.projections.models.defmodel.Component.description' {α : Type} [Num α] (self : (Gen.projections.models.defmodel.Component α)) : String :=
  self.description

@[nospecialize] def Gen.projections.models.defmodel.Component.displacement' {α : Type} [Num α] (self : (Gen.projections.models.defmodel.Component α)) : Gen.projections.models.defmodel.Displacement :=
  self.displacement

@[nospecialize] def Gen.projections.models.defmodel.Displacement.as_str {α : Type} [Num α] (self : Gen.projections.models.defmodel.Displacement) : String :=
  match self with | Gen.projections.models.defmodel.Displacement.None => "none" | Gen.projections.models.defmodel.Displacement.Horizontal => "horizontal" | Gen.projections.models.defmodel.Displacement.Vertical => "vertical" | Gen.projections.models.defmodel.Displacement.ThreeD => "3d"

@[nospecialize] def Gen.projections.models.defmodel.Component.displacement_type {α : Type} [Num α] (self : (Gen.projections.models.defmodel.Component α)) : String :=
  Gen.projections.models.defmodel.Displacement.as_str (α := α) self.displacement

@[nospecialize] def Gen.projections.models.defmodel.Component.extent' {α : Type} [Num α] (self : (Gen.projections.models.defmodel.Component α)) : (Gen.projections.models.defmodel.SpatialExtent α) :=
  self.extent

@[nospecialize] def Gen.projections.models.defmodel.Component.horizontal_uncertainty' {α : Type} [Num α] (self : (Gen.projections.models.defmodel.Component α)) : α :=
  self.horizontal_uncertainty

@[nospecialize] def Gen.projections.models.defmodel.Component.spatial_model' {α : Type} [Num α] (self : (Gen.projections.models.defmodel.Component α)) : Gen.projections.models.defmodel.SpatialModel :=
  self.spatial_model

@[nospecialize] def Gen.projections.models.defmodel.Component.time_function' {α : Type} [Num α] (self : (Gen.projections.models.defmodel.Component α)) : (Gen.projections.models.defmodel.TimeFunction α) :=
  self.time_function

@[nospecialize] def Gen.projections.models.defmodel.Component.uncertainty_type' {α : Type} [Num α] (self : (Gen.projections.models.defmodel.Component α)) : String :=
  self.uncertainty_type

@[nospecialize] def Gen.projections.models.defmodel.Component.vertical_uncertainty' {α : Type} [Num α] (self : (Gen.projections.models.defmodel.Component α)) : α :=
  self.vertical_uncertainty

@[nospecialize] def Gen.projections.models.defmodel.DefmodelError.fmt {α : Type} [Num α] (self : Gen.projections.models.defmodel.DefmodelError) (f : String) : (Except Unit String) := do
  let mut f := f
  match self with
  | Gen.projections.models.defmodel.DefmodelError.Parsing message | Gen.projections.models.defmodel.DefmodelError.Evaluator message =>
    let t'2 := f
    f := f ++ message
    .ok ()
    return f

@[nospecialize] def Gen.projections.models.defmodel.Epoch.as_str {α : Type} [Num α] (self : (Gen.projections.models.defmodel.Epoch α)) : String :=
  self.text

@[nospecialize] def Gen.projections.models.defmodel.Epoch.decimal_year' {α : Type} [Num α] (self : (Gen.projections.models.defmodel.Epoch α)) : α :=
  self.decimal_year

@[nospecialize] def Gen.projections.models.defmodel.EpochScaleFactor.epoch' {α : Type} [Num α] (self : (Gen.projections.models.defmodel.EpochScaleFactor α)) : (Gen.projections.models.defmodel.Epoch α) :=
  self.epoch

@[nospecialize] def Gen.projections.models.defmodel.EpochScaleFactor.scale_factor' {α : Type} [Num α] (self : (Gen.projections.models.defmodel.EpochScaleFactor α)) : α :=
  self.scale_factor

@[nospecialize] def Gen.projections.models.defmodel.Evaluator.fmt {α : Type} [Num α] (self : (Gen.projections.models.defmodel.Evaluator α)) (f : String) : (Except Unit String) := do
  let mut f := f
  let t'1 := f
  f := f ++ ("Evaluator { model: " ++ (Rs.quoted self.model.definition_crs) ++ ", geographic: " ++ (toString self.geographic) ++ ", horizontal_degree: " ++ (toString self.horizontal_degree) ++ ", addition: " ++ (toString self.addition) ++ ", .. }")
  .ok ()
  return f

@[nospecialize] def Gen.projections.models.defmodel.Evaluator.master_file {α : Type} [Num α] (self : (Gen.projections.models.defmodel.Evaluator α)) : (Gen.projections.models.defmodel.MasterFile α) :=
  self.model

@[nospecialize] def Gen.projections.models.defmodel.Grid.easting_northing_offset' {α : Type} [Num α] (self : (Gen.projections.models.defmodel.Grid α)) (u_ix : Int) (u_iy : Int) : (Option (α × α)) :=
  none

@[nospecialize] def Gen.projections.models.defmodel.Grid.easting_northing_z_offset' {α : Type} [Num α] (self : (Gen.projections.models.defmodel.Grid α)) (u_ix : Int) (u_iy : Int) : (Option (α × α × α)) :=
  none

@[nospecialize] def Gen.projections.models.defmodel.Grid.long_lat_offset' {α : Type} [Num α] (self : (Gen.projections.models.defmodel.Grid α)) (u_ix : Int) (u_iy : Int) : (Option (α × α)) :=
  none

@[nospecialize] def Gen.projections.models.defmodel.Grid.long_lat_z_offset' {α : Type} [Num α] (self : (Gen.projections.models.defmodel.Grid α)) (u_ix : Int) (u_iy : Int) : (Option (α × α × α)) :=
  none

@[nospecialize] def Gen.projections.models.defmodel.Grid.z_offset' {α : Type} [Num α] (self : (Gen.projections.models.defmodel.Grid α)) (u_ix : Int) (u_iy : Int) : (Option α) :=
  none

@[nospecialize] def Gen.projections.models.defmodel.MasterFile.authority' {α : Type} [Num α] (self : (Gen.projections.models.defmodel.MasterFile α)) : Gen.projections.models.defmodel.Authority :=
  self.authority

@[nospecialize] def Gen.projections.models.defmodel.TimeExtent.beq {α : Type} [Num α] (a b : (Gen.projections.models.defmodel.TimeExtent α)) : Bool :=
  (Gen.projections.models.defmodel.Epoch.beq (α := α) a.first b.first) && (Gen.projections.models.defmodel.Epoch.beq (α := α) a.last b.last)

@[nospecialize] def Gen.projections.models.defmodel.MasterFile.beq {α : Type} [Num α] (a b : (Gen.projections.models.defmodel.MasterFile α)) : Bool :=
  (decide (a.file_type = b.file_type)) && (decide (a.format_version = b.format_version)) && (decide (a.name = b.name)) && (decide (a.version = b.version)) && (decide (a.license = b.license)) && (decide (a.description = b.description)) && (decide (a.publication_date = b.publication_date)) && (decide (a.authority = b.authority)) && (decide (a.links = b.links)) && (decide (a.source_crs = b.source_crs)) && (decide (a.target_crs = b.target_crs)) && (decide (a.definition_crs = b.definition_crs)) && (decide (a.reference_epoch = b.reference_epoch)) && (decide (a.uncertainty_reference_epoch = b.uncertainty_reference_epoch)) && (decide (a.horizontal_offset_unit = b.horizontal_offset_unit)) && (decide (a.vertical_offset_unit = b.vertical_offset_unit)) && (decide (a.horizontal_uncertainty_type = b.horizontal_uncertainty_type)) && (decide (a.horizontal_uncertainty_unit = b.horizontal_uncertainty_unit)) && (decide (a.vertical_uncertainty_type = b.vertical_uncertainty_type)) && (decide (a.vertical_uncertainty_unit = b.vertical_uncertainty_unit)) && (decide (a.horizontal_offset_method = b.horizontal_offset_method)) && (Gen.projections.models.defmodel.SpatialExtent.beq (α := α) a.extent b.extent) && (Gen.projections.models.defmodel.TimeExtent.beq (α := α) a.time_extent b.time_extent) && (a.components.size == b.components.size && (a.components.zip b.components).all fun x => (Gen.projections.models.defmodel.Component.beq (α := α) x.1 x.2))

@[nospecialize] def Gen.projections.models.defmodel.MasterFile.components' {α : Type} [Num α] (self : (Gen.projections.models.defmodel.MasterFile α)) : (Array (Gen.projections.models.defmodel.Component α)) :=
  self.components

@[nospecialize] def Gen.projections.models.defmodel.MasterFile.description' {α : Type} [Num α] (self : (Gen.projections.models.defmodel.MasterFile α)) : String :=
  self.description

@[nospecialize] def Gen.projections.models.defmodel.MasterFile.extent' {α : Type} [Num α] (self : (Gen.projections.models.defmodel.MasterFile α)) : (Gen.projections.models.defmodel.SpatialExtent α) :=
  self.extent

@[nospecialize] def Gen.projections.models.defmodel.MasterFile.file_type' {α : Type} [Num α] (self : (Gen.projections.models.defmodel.MasterFile α)) : String :=
  self.file_type

@[nospecialize] def Gen.projections.models.defmodel.MasterFile.format_version' {α : Type} [Num α] (self : (Gen.projections.models.defmodel.MasterFile α)) : String :=
  self.format_version

@[nospecialize] def Gen.projections.models.defmodel.MasterFile.horizontal_offset_method' {α : Type} [Num α] (self : (Gen.projections.models.defmodel.MasterFile α)) : String :=
  self.horizontal_offset_method

@[nospecialize] def Gen.projections.models.defmodel.MasterFile.horizontal_offset_unit' {α : Type} [Num α] (self : (Gen.projections.models.defmodel.MasterFile α)) : String :=
  self.horizontal_offset_unit

@[nospecialize] def Gen.projections.models.defmodel.MasterFile.horizontal_uncertainty_type' {α : Type} [Num α] (self : (Gen.projections.models.defmodel.MasterFile α)) : String :=
  self.horizontal_uncertainty_type

@[nospecialize] def Gen.projections.models.defmodel.MasterFile.horizontal_uncertainty_unit' {α : Type} [Num α] (self : (Gen.projections.models.defmodel.MasterFile α)) : String :=
  self.horizontal_uncertainty_unit

@[nospecialize] def Gen.projections.models.defmodel.MasterFile.license' {α : Type} [Num α] (self : (Gen.projections.models.defmodel.MasterFile α)) : String :=
  self.license

@[nospecialize] def Gen.projections.models.defmodel.MasterFile.links' {α : Type} [Num α] (self : (Gen.projections.models.defmodel.MasterFile α)) : (Array Gen.projections.models.defmodel.Link) :=
  self.links

@[nospecialize] def Gen.projections.models.defmodel.MasterFile.name' {α : Type} [Num α] (self : (Gen.projections.models.defmodel.MasterFile α)) : String :=
  self.name

@[nospecialize] def Gen.projections.models.defmodel.MasterFile.publication_date' {α : Type} [Num α] (self : (Gen.projections.models.defmodel.MasterFile α)) : String :=
  self.publication_date

@[nospecialize] def Gen.projections.models.defmodel.MasterFile.reference_epoch' {α : Type} [Num α] (self : (Gen.projections.models.defmodel.MasterFile α)) : String :=
  self.reference_epoch

@[nospecialize] def Gen.projections.models.defmodel.MasterFile.source_crs' {α : Type} [Num α] (self : (Gen.projections.models.defmodel.MasterFile α)) : String :=
  self.source_crs

@[nospecialize] def Gen.projections.models.defmodel.MasterFile.target_crs' {α : Type} [Num α] (self : (Gen.projections.models.defmodel.MasterFile α)) : String :=
  self.target_crs

@[nospecialize] def Gen.projections.models.defmodel.MasterFile.time_extent' {α : Type} [Num α] (self : (Gen.projections.models.defmodel.MasterFile α)) : (Gen.projections.models.defmodel.TimeExtent α) :=
  self.time_extent

@[nospecialize] def Gen.projections.models.defmodel.MasterFile.uncertainty_reference_epoch' {α : Type} [Num α] (self : (Gen.projections.models.defmodel.MasterFile α)) : String :=
  self.uncertainty_reference_epoch

@[nospecialize] def Gen.projections.models.defmodel.MasterFile.version' {α : Type} [Num α] (self : (Gen.projections.models.defmodel.MasterFile α)) : String :=
  self.version

@[nospecialize] def Gen.projections.models.defmodel.MasterFile.vertical_offset_unit' {α : Type} [Num α] (self : (Gen.projections.models.defmodel.MasterFile α)) : String :=
  self.vertical_offset_unit

@[nospecialize] def Gen.projections.models.defmodel.MasterFile.vertical_uncertainty_type' {α : Type} [Num α] (self : (Gen.projections.models.defmodel.MasterFile α)) : String :=
  self.vertical_uncertainty_type

@[nospecialize] def Gen.projections.models.defmodel.MasterFile.vertical_uncertainty_unit' {α : Type} [Num α] (self : (Gen.projections.models.defmodel.MasterFile α)) : String :=
  self.vertical_uncertainty_unit

@[nospecialize] def Gen.projections.models.defmodel.SpatialExtent.maxx' {α : Type} [Num α] (self : (Gen.projections.models.defmodel.SpatialExtent α)) : α :=
  self.maxx

@[nospecialize] def Gen.projections.models.defmodel.SpatialExtent.maxy' {α : Type} [Num α] (self : (Gen.projections.models.defmodel.SpatialExtent α)) : α :=
  self.maxy

@[nospecialize] def Gen.projections.models.defmodel.SpatialExtent.minx' {α : Type} [Num α] (self : (Gen.projections.models.defmodel.SpatialExtent α)) : α :=
  self.minx

@[nospecialize] def Gen.projections.models.defmodel.SpatialExtent.miny' {α : Type} [Num α] (self : (Gen.projections.models.defmodel.SpatialExtent α)) : α :=
  self.miny

@[nospecialize] def Gen.projections.models.defmodel.SpatialModel.filename' {α : Type} [Num α] (self : Gen.projections.models.defmodel.SpatialModel) : String :=
  self.filename

@[nospecialize] def Gen.projections.models.defmodel.SpatialModel.interpolation_method' {α : Type} [Num α] (self : Gen.projections.models.defmodel.SpatialModel) : String :=
  self.interpolation_method

@[nospecialize] def Gen.projections.models.defmodel.SpatialModel.md5_checksum' {α : Type} [Num α] (self : Gen.projections.models.defmodel.SpatialModel) : String :=
  self.md5_checksum

@[nospecialize] def Gen.projections.models.defmodel.SpatialModel.model_type' {α : Type} [Num α] (self : Gen.projections.models.defmodel.SpatialModel) : String :=
  self.model_type

@[nospecialize] def Gen.projections.models.defmodel.TimeExtent.first' {α : Type} [Num α] (self : (Gen.projections.models.defmodel.TimeExtent α)) : (Gen.projections.models.defmodel.Epoch α) :=
  self.first

@[nospecialize] def Gen.projections.models.defmodel.TimeExtent.last' {α : Type} [Num α] (self : (Gen.projections.models.defmodel.TimeExtent α)) : (Gen.projections.models.defmodel.Epoch α) :=
  self.last

@[nospecialize] def Gen.projections.models.defmodel.TimeFunction.type_name {α : Type} [Num α] (self : (Gen.projections.models.defmodel.TimeFunction α)) : String :=
  match self with | Gen.projections.models.defmodel.TimeFunction.Constant => "constant" | Gen.projections.models.defmodel.TimeFunction.Velocity _ => "velocity" | Gen.projections.models.defmodel.TimeFunction.Step _ => "step" | Gen.projections.models.defmodel.TimeFunction.ReverseStep _ => "reverse_step" | Gen.projections.models.defmodel.TimeFunction.Piecewise _ _ _ => "piecewise" | Gen.projections.models.defmodel.TimeFunction.Exponential _ _ _ _ _ _ => "exponential"

end ProjModel
