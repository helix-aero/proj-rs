-- Written by formal/extract from src/projections/models/defmodel.rs. Do not edit.
import ProjModel.Text
import ProjModel.Gen.projections.models.json

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

def Gen.projections.models.defmodel.keys {α : Type} [Num α] : (Array String) :=
  #["model"]

structure Gen.projections.models.defmodel.Authority where
  name : String
  url : String
  address : String
  email : String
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

def Gen.projections.models.defmodel.Bound.as_str {α : Type} [Num α] (self : Gen.projections.models.defmodel.Bound) : String :=
  match self with | Gen.projections.models.defmodel.Bound.Zero => "zero" | Gen.projections.models.defmodel.Bound.Constant => "constant" | Gen.projections.models.defmodel.Bound.Linear => "linear"

inductive Gen.projections.models.defmodel.DefmodelError where
  | Parsing (f0 : String)
  | Evaluator (f0 : String)
deriving Inhabited, Repr, DecidableEq

def Gen.projections.models.defmodel.parsing {α : Type} [Num α] {T' : Type} [Inhabited T'] (message : String) : (Except Gen.projections.models.defmodel.DefmodelError T') :=
  .error (Gen.projections.models.defmodel.DefmodelError.Parsing message)

def Gen.projections.models.defmodel.Bound.parse {α : Type} [Num α] (text : String) (message : String) : (Except Gen.projections.models.defmodel.DefmodelError Gen.projections.models.defmodel.Bound) :=
  match text with | "zero" => .ok Gen.projections.models.defmodel.Bound.Zero | "constant" => .ok Gen.projections.models.defmodel.Bound.Constant | "linear" => .ok Gen.projections.models.defmodel.Bound.Linear | _ => ((Gen.projections.models.defmodel.parsing (α := α)) message : (Except Gen.projections.models.defmodel.DefmodelError Gen.projections.models.defmodel.Bound))

structure Gen.projections.models.defmodel.Bounds (α : Type) where
  minx : α
  miny : α
  maxx : α
  maxy : α
deriving Inhabited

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

def Gen.projections.models.defmodel.SpatialExtent.beq {α : Type} [Num α] (a b : (Gen.projections.models.defmodel.SpatialExtent α)) : Bool :=
  (decide (Num.eq a.minx b.minx)) && (decide (Num.eq a.miny b.miny)) && (decide (Num.eq a.maxx b.maxx)) && (decide (Num.eq a.maxy b.maxy))

def Gen.projections.models.defmodel.Epoch.beq {α : Type} [Num α] (a b : (Gen.projections.models.defmodel.Epoch α)) : Bool :=
  (decide (a.text = b.text)) && (decide (Num.eq a.decimal_year b.decimal_year))

def Gen.projections.models.defmodel.EpochScaleFactor.beq {α : Type} [Num α] (a b : (Gen.projections.models.defmodel.EpochScaleFactor α)) : Bool :=
  (Gen.projections.models.defmodel.Epoch.beq (α := α) a.epoch b.epoch) && (decide (Num.eq a.scale_factor b.scale_factor))

def Gen.projections.models.defmodel.TimeFunction.beq {α : Type} [Num α] (a b : (Gen.projections.models.defmodel.TimeFunction α)) : Bool :=
  match a, b with
  | .Constant , .Constant  => true
  | .Velocity x0, .Velocity y0 => (Gen.projections.models.defmodel.Epoch.beq (α := α) x0 y0)
  | .Step x0, .Step y0 => (Gen.projections.models.defmodel.Epoch.beq (α := α) x0 y0)
  | .ReverseStep x0, .ReverseStep y0 => (Gen.projections.models.defmodel.Epoch.beq (α := α) x0 y0)
  | .Piecewise x0 x1 x2, .Piecewise y0 y1 y2 => (decide (x0 = y0)) && (decide (x1 = y1)) && (x2.size == y2.size && (x2.zip y2).all fun x => (Gen.projections.models.defmodel.EpochScaleFactor.beq (α := α) x.1 x.2))
  | .Exponential x0 x1 x2 x3 x4 x5, .Exponential y0 y1 y2 y3 y4 y5 => (Gen.projections.models.defmodel.Epoch.beq (α := α) x0 y0) && (match x1, y1 with | some x, some y => (Gen.projections.models.defmodel.Epoch.beq (α := α) x y) | none, none => true | _, _ => false) && (decide (Num.eq x2 y2)) && (decide (Num.eq x3 y3)) && (decide (Num.eq x4 y4)) && (decide (Num.eq x5 y5))
  | _, _ => false

def Gen.projections.models.defmodel.Component.beq {α : Type} [Num α] (a b : (Gen.projections.models.defmodel.Component α)) : Bool :=
  (decide (a.description = b.description)) && (decide (a.displacement = b.displacement)) && (decide (a.uncertainty_type = b.uncertainty_type)) && (decide (Num.eq a.horizontal_uncertainty b.horizontal_uncertainty)) && (decide (Num.eq a.vertical_uncertainty b.vertical_uncertainty)) && (Gen.projections.models.defmodel.SpatialExtent.beq (α := α) a.extent b.extent) && (decide (a.spatial_model = b.spatial_model)) && (Gen.projections.models.defmodel.TimeFunction.beq (α := α) a.time_function b.time_function)

def Gen.projections.models.defmodel.Component.description' {α : Type} [Num α] (self : (Gen.projections.models.defmodel.Component α)) : String :=
  self.description

def Gen.projections.models.defmodel.Component.displacement' {α : Type} [Num α] (self : (Gen.projections.models.defmodel.Component α)) : Gen.projections.models.defmodel.Displacement :=
  self.displacement

def Gen.projections.models.defmodel.Displacement.as_str {α : Type} [Num α] (self : Gen.projections.models.defmodel.Displacement) : String :=
  match self with | Gen.projections.models.defmodel.Displacement.None => "none" | Gen.projections.models.defmodel.Displacement.Horizontal => "horizontal" | Gen.projections.models.defmodel.Displacement.Vertical => "vertical" | Gen.projections.models.defmodel.Displacement.ThreeD => "3d"

def Gen.projections.models.defmodel.Component.displacement_type {α : Type} [Num α] (self : (Gen.projections.models.defmodel.Component α)) : String :=
  Gen.projections.models.defmodel.Displacement.as_str (α := α) self.displacement

def Gen.projections.models.defmodel.Component.extent' {α : Type} [Num α] (self : (Gen.projections.models.defmodel.Component α)) : (Gen.projections.models.defmodel.SpatialExtent α) :=
  self.extent

def Gen.projections.models.defmodel.Component.horizontal_uncertainty' {α : Type} [Num α] (self : (Gen.projections.models.defmodel.Component α)) : α :=
  self.horizontal_uncertainty

def Gen.projections.models.defmodel.Component.spatial_model' {α : Type} [Num α] (self : (Gen.projections.models.defmodel.Component α)) : Gen.projections.models.defmodel.SpatialModel :=
  self.spatial_model

def Gen.projections.models.defmodel.Component.time_function' {α : Type} [Num α] (self : (Gen.projections.models.defmodel.Component α)) : (Gen.projections.models.defmodel.TimeFunction α) :=
  self.time_function

def Gen.projections.models.defmodel.Component.uncertainty_type' {α : Type} [Num α] (self : (Gen.projections.models.defmodel.Component α)) : String :=
  self.uncertainty_type

def Gen.projections.models.defmodel.Component.vertical_uncertainty' {α : Type} [Num α] (self : (Gen.projections.models.defmodel.Component α)) : α :=
  self.vertical_uncertainty

def Gen.projections.models.defmodel.DEG_TO_RAD {α : Type} [Num α] : α :=
  (Num.pi : α) / (180.0 : α)

def Gen.projections.models.defmodel.Displacement.parse {α : Type} [Num α] (text : String) : (Except Gen.projections.models.defmodel.DefmodelError Gen.projections.models.defmodel.Displacement) :=
  match text with | "none" => .ok Gen.projections.models.defmodel.Displacement.None | "horizontal" => .ok Gen.projections.models.defmodel.Displacement.Horizontal | "vertical" => .ok Gen.projections.models.defmodel.Displacement.Vertical | "3d" => .ok Gen.projections.models.defmodel.Displacement.ThreeD | _ => ((Gen.projections.models.defmodel.parsing (α := α)) "Unsupported value for displacement_type" : (Except Gen.projections.models.defmodel.DefmodelError Gen.projections.models.defmodel.Displacement))

def Gen.projections.models.defmodel.Epoch.as_str {α : Type} [Num α] (self : (Gen.projections.models.defmodel.Epoch α)) : String :=
  self.text

def Gen.projections.models.defmodel.Epoch.decimal_year' {α : Type} [Num α] (self : (Gen.projections.models.defmodel.Epoch α)) : α :=
  self.decimal_year

def Gen.projections.models.defmodel.EpochScaleFactor.epoch' {α : Type} [Num α] (self : (Gen.projections.models.defmodel.EpochScaleFactor α)) : (Gen.projections.models.defmodel.Epoch α) :=
  self.epoch

def Gen.projections.models.defmodel.EpochScaleFactor.scale_factor' {α : Type} [Num α] (self : (Gen.projections.models.defmodel.EpochScaleFactor α)) : α :=
  self.scale_factor

structure Gen.projections.models.defmodel.Link where
  href : String
  rel : String
  type_ : String
  title : String
deriving Inhabited, Repr, DecidableEq

def Gen.projections.models.defmodel.MAX_WRAPPED_LONGITUDE {α : Type} [Num α] : α :=
  (1.0e4 : α)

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

def Gen.projections.models.defmodel.MasterFile.authority' {α : Type} [Num α] (self : (Gen.projections.models.defmodel.MasterFile α)) : Gen.projections.models.defmodel.Authority :=
  self.authority

def Gen.projections.models.defmodel.TimeExtent.beq {α : Type} [Num α] (a b : (Gen.projections.models.defmodel.TimeExtent α)) : Bool :=
  (Gen.projections.models.defmodel.Epoch.beq (α := α) a.first b.first) && (Gen.projections.models.defmodel.Epoch.beq (α := α) a.last b.last)

def Gen.projections.models.defmodel.MasterFile.beq {α : Type} [Num α] (a b : (Gen.projections.models.defmodel.MasterFile α)) : Bool :=
  (decide (a.file_type = b.file_type)) && (decide (a.format_version = b.format_version)) && (decide (a.name = b.name)) && (decide (a.version = b.version)) && (decide (a.license = b.license)) && (decide (a.description = b.description)) && (decide (a.publication_date = b.publication_date)) && (decide (a.authority = b.authority)) && (decide (a.links = b.links)) && (decide (a.source_crs = b.source_crs)) && (decide (a.target_crs = b.target_crs)) && (decide (a.definition_crs = b.definition_crs)) && (decide (a.reference_epoch = b.reference_epoch)) && (decide (a.uncertainty_reference_epoch = b.uncertainty_reference_epoch)) && (decide (a.horizontal_offset_unit = b.horizontal_offset_unit)) && (decide (a.vertical_offset_unit = b.vertical_offset_unit)) && (decide (a.horizontal_uncertainty_type = b.horizontal_uncertainty_type)) && (decide (a.horizontal_uncertainty_unit = b.horizontal_uncertainty_unit)) && (decide (a.vertical_uncertainty_type = b.vertical_uncertainty_type)) && (decide (a.vertical_uncertainty_unit = b.vertical_uncertainty_unit)) && (decide (a.horizontal_offset_method = b.horizontal_offset_method)) && (Gen.projections.models.defmodel.SpatialExtent.beq (α := α) a.extent b.extent) && (Gen.projections.models.defmodel.TimeExtent.beq (α := α) a.time_extent b.time_extent) && (a.components.size == b.components.size && (a.components.zip b.components).all fun x => (Gen.projections.models.defmodel.Component.beq (α := α) x.1 x.2))

def Gen.projections.models.defmodel.MasterFile.components' {α : Type} [Num α] (self : (Gen.projections.models.defmodel.MasterFile α)) : (Array (Gen.projections.models.defmodel.Component α)) :=
  self.components

def Gen.projections.models.defmodel.MasterFile.extent' {α : Type} [Num α] (self : (Gen.projections.models.defmodel.MasterFile α)) : (Gen.projections.models.defmodel.SpatialExtent α) :=
  self.extent

def Gen.projections.models.defmodel.MasterFile.links' {α : Type} [Num α] (self : (Gen.projections.models.defmodel.MasterFile α)) : (Array Gen.projections.models.defmodel.Link) :=
  self.links

def Gen.projections.models.defmodel.MasterFile.time_extent' {α : Type} [Num α] (self : (Gen.projections.models.defmodel.MasterFile α)) : (Gen.projections.models.defmodel.TimeExtent α) :=
  self.time_extent

inductive Gen.projections.models.defmodel.Pass where
  | Forward
  | Inverse
deriving Inhabited, Repr, DecidableEq
def Gen.projections.models.defmodel.Pass.toIdx : Gen.projections.models.defmodel.Pass → Int
  | .Forward => 0
  | .Inverse => 1

def Gen.projections.models.defmodel.SpatialExtent.maxx' {α : Type} [Num α] (self : (Gen.projections.models.defmodel.SpatialExtent α)) : α :=
  self.maxx

def Gen.projections.models.defmodel.SpatialExtent.maxy' {α : Type} [Num α] (self : (Gen.projections.models.defmodel.SpatialExtent α)) : α :=
  self.maxy

def Gen.projections.models.defmodel.SpatialExtent.minx' {α : Type} [Num α] (self : (Gen.projections.models.defmodel.SpatialExtent α)) : α :=
  self.minx

def Gen.projections.models.defmodel.SpatialExtent.miny' {α : Type} [Num α] (self : (Gen.projections.models.defmodel.SpatialExtent α)) : α :=
  self.miny

def Gen.projections.models.defmodel.SpatialExtent.normalized {α : Type} [Num α] (self : (Gen.projections.models.defmodel.SpatialExtent α)) (geographic : Bool) : (Gen.projections.models.defmodel.Bounds α) :=
  (let scale := if geographic = true then (Gen.projections.models.defmodel.DEG_TO_RAD (α := α) : α) else (1.0 : α); ({ minx := self.minx * scale, miny := self.miny * scale, maxx := self.maxx * scale, maxy := self.maxy * scale } : (Gen.projections.models.defmodel.Bounds α)))

def Gen.projections.models.defmodel.member {α : Type} [Num α] (object : (Array (String × (Gen.projections.models.json.Value α)))) (key : String) : (Except Gen.projections.models.defmodel.DefmodelError (Gen.projections.models.json.Value α)) :=
  Rs.okOr (Rs.mapGet object key) (Gen.projections.models.defmodel.DefmodelError.Parsing ("Missing \"" ++ key ++ "\" key"))

def Gen.projections.models.defmodel.req_array {α : Type} [Num α] (object : (Array (String × (Gen.projections.models.json.Value α)))) (key : String) : (Except Gen.projections.models.defmodel.DefmodelError (Array (Gen.projections.models.json.Value α))) := do
  let t'1 ← (Gen.projections.models.defmodel.member (α := α)) object key
  Rs.okOr (Gen.projections.models.json.Value.as_array (α := α) t'1) (Gen.projections.models.defmodel.DefmodelError.Parsing ("The value of \"" ++ key ++ "\" should be a array"))

def Gen.projections.models.defmodel.req_object {α : Type} [Num α] (object : (Array (String × (Gen.projections.models.json.Value α)))) (key : String) : (Except Gen.projections.models.defmodel.DefmodelError (Array (String × (Gen.projections.models.json.Value α)))) := do
  let t'1 ← (Gen.projections.models.defmodel.member (α := α)) object key
  Rs.okOr (Gen.projections.models.json.Value.as_object (α := α) t'1) (Gen.projections.models.defmodel.DefmodelError.Parsing ("The value of \"" ++ key ++ "\" should be a object"))

def Gen.projections.models.defmodel.req_string {α : Type} [Num α] (object : (Array (String × (Gen.projections.models.json.Value α)))) (key : String) : (Except Gen.projections.models.defmodel.DefmodelError String) := do
  let t'1 ← (Gen.projections.models.defmodel.member (α := α)) object key
  Rs.okOr (Option.map (fun (x__ : String) => x__) (Gen.projections.models.json.Value.as_str (α := α) t'1)) (Gen.projections.models.defmodel.DefmodelError.Parsing ("The value of \"" ++ key ++ "\" should be a string"))

def Gen.projections.models.defmodel.SpatialExtent.parse {α : Type} [Num α] (object : (Array (String × (Gen.projections.models.json.Value α)))) : (Except Gen.projections.models.defmodel.DefmodelError (Gen.projections.models.defmodel.SpatialExtent α)) := do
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

def Gen.projections.models.defmodel.SpatialModel.filename' {α : Type} [Num α] (self : Gen.projections.models.defmodel.SpatialModel) : String :=
  self.filename

def Gen.projections.models.defmodel.SpatialModel.interpolation_method' {α : Type} [Num α] (self : Gen.projections.models.defmodel.SpatialModel) : String :=
  self.interpolation_method

def Gen.projections.models.defmodel.SpatialModel.md5_checksum' {α : Type} [Num α] (self : Gen.projections.models.defmodel.SpatialModel) : String :=
  self.md5_checksum

def Gen.projections.models.defmodel.SpatialModel.model_type' {α : Type} [Num α] (self : Gen.projections.models.defmodel.SpatialModel) : String :=
  self.model_type

def Gen.projections.models.defmodel.opt_string {α : Type} [Num α] (object : (Array (String × (Gen.projections.models.json.Value α)))) (key : String) : (Except Gen.projections.models.defmodel.DefmodelError String) :=
  if (Rs.mapHas object key) = true then ((Gen.projections.models.defmodel.req_string (α := α)) object key) else (.ok "")

def Gen.projections.models.defmodel.SpatialModel.parse {α : Type} [Num α] (object : (Array (String × (Gen.projections.models.json.Value α)))) : (Except Gen.projections.models.defmodel.DefmodelError Gen.projections.models.defmodel.SpatialModel) := do
  let t'1 ← (Gen.projections.models.defmodel.req_string (α := α)) object "type"
  let model_type := t'1
  let t'2 ← (Gen.projections.models.defmodel.req_string (α := α)) object "interpolation_method"
  let interpolation_method := t'2
  if (interpolation_method ≠ "bilinear") ∧ (interpolation_method ≠ "geocentric_bilinear") then
    return (← ((Gen.projections.models.defmodel.parsing (α := α)) "Unsupported value for interpolation_method" : (Except Gen.projections.models.defmodel.DefmodelError Gen.projections.models.defmodel.SpatialModel)))
  let t'3 ← (Gen.projections.models.defmodel.req_string (α := α)) object "filename"
  let t'4 ← (Gen.projections.models.defmodel.opt_string (α := α)) object "md5_checksum"
  return ({ model_type := model_type, interpolation_method := interpolation_method, filename := t'3, md5_checksum := t'4 } : Gen.projections.models.defmodel.SpatialModel)

def Gen.projections.models.defmodel.TimeExtent.first' {α : Type} [Num α] (self : (Gen.projections.models.defmodel.TimeExtent α)) : (Gen.projections.models.defmodel.Epoch α) :=
  self.first

def Gen.projections.models.defmodel.TimeExtent.last' {α : Type} [Num α] (self : (Gen.projections.models.defmodel.TimeExtent α)) : (Gen.projections.models.defmodel.Epoch α) :=
  self.last

def Gen.projections.models.defmodel.piecewise {α : Type} [Num α] (before : Gen.projections.models.defmodel.Bound) (after : Gen.projections.models.defmodel.Bound) (model : (Array (Gen.projections.models.defmodel.EpochScaleFactor α))) (time : α) : α := Id.run do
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

def Gen.projections.models.defmodel.TimeFunction.evaluate_at {α : Type} [Num α] (self : (Gen.projections.models.defmodel.TimeFunction α)) (decimal_year : α) : α := Id.run do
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
    let t := match end_epoch with | .some end' => Num.min decimal_year end'.decimal_year | .none => decimal_year
    return initial_scale_factor + ((final_scale_factor - initial_scale_factor) * ((1.0 : α) - (Num.exp ((-(t - t0)) / relaxation_constant))))

def Gen.projections.models.defmodel.TimeFunction.type_name {α : Type} [Num α] (self : (Gen.projections.models.defmodel.TimeFunction α)) : String :=
  match self with | Gen.projections.models.defmodel.TimeFunction.Constant => "constant" | Gen.projections.models.defmodel.TimeFunction.Velocity _ => "velocity" | Gen.projections.models.defmodel.TimeFunction.Step _ => "step" | Gen.projections.models.defmodel.TimeFunction.ReverseStep _ => "reverse_step" | Gen.projections.models.defmodel.TimeFunction.Piecewise _ _ _ => "piecewise" | Gen.projections.models.defmodel.TimeFunction.Exponential _ _ _ _ _ _ => "exponential"

structure Gen.projections.models.defmodel.Weights (α : Type) where
  m00 : α
  m10 : α
  m01 : α
  m11 : α
deriving Inhabited

def Gen.projections.models.defmodel.bbox_check {α : Type} [Num α] (x : α) (y : α) (pass : Gen.projections.models.defmodel.Pass) (bounds : (Gen.projections.models.defmodel.Bounds α)) (eps : α) (margin : α) : (Bool × α × α) := Id.run do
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

def Gen.projections.models.defmodel.dim {α : Type} [Num α] (value : Int) : α :=
  (Num.ofInt value : α)

def Gen.projections.models.defmodel.east_north_to_lonlat {α : Type} [Num α] (cosphi : α) (de : α) (dn : α) (a : α) (b : α) (es : α) : (α × α) :=
  (let one_minus_x := es * ((1.0 : α) - (cosphi * cosphi)); let x := (1.0 : α) - one_minus_x; let sqrt_x := Num.sqrt x; let dlam := (de * sqrt_x) / (a * cosphi); let dphi := (((dn * a) * sqrt_x) * x) / (b * b); (dlam, dphi))

def Gen.projections.models.defmodel.enu {α : Type} [Num α] (sinlam : α) (coslam : α) (sinphi : α) (cosphi : α) (de : α) (dn : α) : (α × α × α) :=
  (let north_sin := dn * sinphi; (((-de) * sinlam) - (north_sin * coslam), (de * coslam) - (north_sin * sinlam), dn * cosphi))

def Gen.projections.models.defmodel.eval_error {α : Type} [Num α] {T' : Type} [Inhabited T'] (message : String) : (Except Gen.projections.models.defmodel.DefmodelError T') :=
  .error (Gen.projections.models.defmodel.DefmodelError.Evaluator message)

def Gen.projections.models.defmodel.geocentric_to_geodetic {α : Type} [Num α] (x : α) (y : α) (z : α) (a : α) (es : α) : (α × α) := Id.run do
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

def Gen.projections.models.defmodel.geodetic_to_geocentric {α : Type} [Num α] (lam : α) (phi : α) (a : α) (es : α) : (α × α × α) :=
  (let sinphi := Num.sin phi; let n := a / (Num.sqrt ((1.0 : α) - ((es * sinphi) * sinphi))); ((n * (Num.cos phi)) * (Num.cos lam), (n * (Num.cos phi)) * (Num.sin lam), (n * ((1.0 : α) - es)) * sinphi))

def Gen.projections.models.defmodel.req_number {α : Type} [Num α] (object : (Array (String × (Gen.projections.models.json.Value α)))) (key : String) : (Except Gen.projections.models.defmodel.DefmodelError α) := do
  let t'1 ← (Gen.projections.models.defmodel.member (α := α)) object key
  Rs.okOr (Gen.projections.models.json.Value.as_f64 (α := α) t'1) (Gen.projections.models.defmodel.DefmodelError.Parsing ("The value of \"" ++ key ++ "\" should be a number"))

def Gen.projections.models.defmodel.opt_number {α : Type} [Num α] (object : (Array (String × (Gen.projections.models.json.Value α)))) (key : String) : (Except Gen.projections.models.defmodel.DefmodelError α) :=
  if (Rs.mapHas object key) = true then ((Gen.projections.models.defmodel.req_number (α := α)) object key) else (.ok (Num.nan : α))

def Gen.projections.models.defmodel.trunc_nonneg {α : Type} [Num α] (value : α) : Int :=
  (let truncated := Rs.satInt (-(2 ^ 31)) (2 ^ 31 - 1) value; if truncated ≤ (0 : Int) then (0 : Int) else (Rs.wrapU 64 truncated))

end ProjModel
