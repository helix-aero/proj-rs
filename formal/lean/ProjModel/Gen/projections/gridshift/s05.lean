-- Written by formal/extract from src/projections/gridshift/mod.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.ellipsoid
import ProjModel.Gen.engine.s00
import ProjModel.Gen.engine.s01
import ProjModel.Gen.network.s02
import ProjModel.Gen.network.s04
import ProjModel.Gen.projections.gridshift.ntv2.s01
import ProjModel.Gen.projections.gridshift.s00
import ProjModel.Gen.projections.gridshift.s01
import ProjModel.Gen.projections.gridshift.tiles.s01
import ProjModel.Gen.projections.gridshift.tiles.s04

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

structure Gen.projections.gridshift.Node (α : Type) where
  width : Int
  height : Int
  extent : (Gen.projections.gridshift.Extent α)
  bottom_up : Bool
  spp : Int
  samples : (Gen.projections.gridshift.tiles.Samples α)
  scale : (Array α)
  offset : (Array α)
  nodata : (Option α)
  meta' : (Array ((Int × String) × String))
  grid_name : String
  parent_name : String
  children : (Array Int)
  inherit : (Option Int)
  horizontal : (Option (Gen.projections.gridshift.HorizSpec α))
  vertical : (Option Int)
deriving Inhabited

structure Gen.projections.gridshift.GridSet (α : Type) where
  nodes : (Array (Gen.projections.gridshift.Node α))
  roots : (Array Int)
  first_root : (Option Int)
  null : Bool
deriving Inhabited

structure Gen.projections.gridshift.GridSets (α : Type) where
  grids : String
  open' : (String → (Except Gen.projections.gridshift.Fail (Gen.projections.gridshift.GridSet α)))
  network : (Gen.network.GridContext α)
  current : (Option (Array (Gen.projections.gridshift.GridSet α)))
deriving Inhabited

structure Gen.projections.gridshift.Generic (α : Type) where
  sets : (Gen.projections.gridshift.GridSets α)
  model : (Gen.projections.gridshift.Model α)
  a : α
  es : α
deriving Inhabited

def Gen.projections.gridshift.Generic.distance_ellipsoid {α : Type} [Num α] (self : (Gen.projections.gridshift.Generic α)) : (α × α) :=
  (self.a, self.es)

inductive Gen.projections.gridshift.Located (α : Type) where
  | Null
  | At (f0 : (Gen.projections.gridshift.GridSet α)) (f1 : Int)
deriving Inhabited

opaque Gen.projections.gridshift.Generic.one {α : Type} [Num α] (a0 : (Gen.projections.gridshift.Generic α)) (a1 : (Array (Gen.projections.gridshift.GridSet α))) (a2 : String) (a3 : Gen.projections.gridshift.Pass) (a4 : (Gen.engine.Coord α)) (a5 : Gen.projections.gridshift.Way) (a6 : (Gen.projections.gridshift.Located α)) : (Except Gen.engine.TransformError (Gen.engine.Coord α))

partial def Gen.projections.gridshift.GridSet.deepest {α : Type} [Num α] (self : (Gen.projections.gridshift.GridSet α)) (id' : Int) (x : α) (y : α) (eps_mode : Gen.projections.gridshift.Eps) : Int := Id.run do
  for child in (Rs.idx self.nodes id').children do
    let eps := match eps_mode with | Gen.projections.gridshift.Eps.Horizontal => Gen.projections.gridshift.Extent.epsilon (α := α) (Rs.idx self.nodes child).extent | Gen.projections.gridshift.Eps.Strict => (0.0 : α)
    if ((Gen.projections.gridshift.point_in (α := α)) (Rs.idx self.nodes child).extent x y eps) = true then
      return Gen.projections.gridshift.GridSet.deepest (α := α) self child x y eps_mode
  return id'

def Gen.projections.gridshift.Node.own_meta {α : Type} [Num α] (self : (Gen.projections.gridshift.Node α)) (sample : Int) (key : String) : String :=
  (Rs.mapGet self.meta' (sample, key)).getD default

def Gen.projections.gridshift.GridSet.meta_of {α : Type} [Num α] (self : (Gen.projections.gridshift.GridSet α)) (id' : Int) (sample : Int) (key : String) : String := Id.run do
  let own := Gen.projections.gridshift.Node.own_meta (α := α) (Rs.idx self.nodes id') sample key
  if ¬ (own.isEmpty = true) then
    return own
  match (Rs.idx self.nodes id').inherit with
  | some source =>
    let t'3 := id'
    return Gen.projections.gridshift.Node.own_meta (α := α) (Rs.idx self.nodes source) sample key
  | _ =>
    let t'6 := id'
    pure ()
  return ""

def Gen.projections.gridshift.GridSet.kind_of {α : Type} [Num α] (self : (Gen.projections.gridshift.GridSet α)) (id' : Int) : String :=
  Gen.projections.gridshift.GridSet.meta_of (α := α) self id' (-1 : Int) "TYPE"

def Gen.projections.gridshift.GridSet.locate_type {α : Type} [Num α] (self : (Gen.projections.gridshift.GridSet α)) (kind : String) (x : α) (y : α) : (Option Gen.projections.gridshift.Hit) := Id.run do
  if self.null = true then
    return some Gen.projections.gridshift.Hit.Null
  for root in self.roots do
    if (Gen.projections.gridshift.GridSet.kind_of (α := α) self root) ≠ kind then
      continue
    if ((Gen.projections.gridshift.point_in (α := α)) (Rs.idx self.nodes root).extent x y (0.0 : α)) = true then
      return some (Gen.projections.gridshift.Hit.Grid (Gen.projections.gridshift.GridSet.deepest (α := α) self root x y Gen.projections.gridshift.Eps.Strict))
  return none

def Gen.projections.gridshift.find_typed {α : Type} [Num α] (sets : (Array (Gen.projections.gridshift.GridSet α))) (kind : String) (x : α) (y : α) : (Option (Gen.projections.gridshift.Located α)) := Id.run do
  for set in sets do
    match Gen.projections.gridshift.GridSet.locate_type (α := α) set kind x y with
    | some hit =>
      return some (match hit with | Gen.projections.gridshift.Hit.Null => Gen.projections.gridshift.Located.Null | Gen.projections.gridshift.Hit.Grid id' => Gen.projections.gridshift.Located.At set id')
    | _ =>
      pure ()
  return none

def Gen.projections.gridshift.Generic.apply {α : Type} [Num α] (self : (Gen.projections.gridshift.Generic α)) (sets : (Array (Gen.projections.gridshift.GridSet α))) (coord : (Gen.engine.Coord α)) (way : Gen.projections.gridshift.Way) : (Except Gen.engine.TransformError (Gen.engine.Coord α)) := do
  let mut t'1 : (Gen.engine.Coord α) := default
  if self.model.space = Gen.projections.gridshift.Domain.Projected then
    if ((¬ ((Num.isFinite coord.x) = true)) ∨ (¬ ((Num.isFinite coord.y) = true))) ∨ (¬ ((Num.isFinite coord.z) = true)) then
      throw Gen.engine.TransformError.NonFinite
    t'1 := coord
  else
    let t'2 ← (Gen.projections.gridshift.geographic_in (α := α)) coord
    t'1 := t'2
  let coord'3 := t'1
  if (sets.isEmpty = true) ∨ (self.model.main.isEmpty = true) then
    throw Gen.engine.TransformError.OutsideGrid
  let vertical_only := !(self.model.mix.geog3d || self.model.mix.horizontal)
  let mut kind := self.model.main
  let mut found_3d := false
  let mut t'4 : (Gen.projections.gridshift.Located α) := default
  let t'5 := (Gen.projections.gridshift.find_typed (α := α)) sets kind coord'3.x coord'3.y
  match t'5 with
  | some hit =>
    if self.model.mix.geog3d = true then
      found_3d := true
    t'4 := hit
  | none =>
    if ((self.model.mix.geog3d = true) ∧ (self.model.mix.horizontal = true)) then
      kind := "HORIZONTAL_OFFSET"
      let t'6 ← Rs.okOr ((Gen.projections.gridshift.find_typed (α := α)) sets kind coord'3.x coord'3.y) Gen.engine.TransformError.OutsideGrid
      t'4 := t'6
    else
      match t'5 with
      | none =>
        throw Gen.engine.TransformError.OutsideGrid
      | _ =>
        throw default
  | _ =>
    match t'5 with
    | none =>
      throw Gen.engine.TransformError.OutsideGrid
    | _ =>
      throw default
  let located := t'4
  let pass := if vertical_only = true then Gen.projections.gridshift.Pass.Vertical else Gen.projections.gridshift.Pass.Full
  let t'7 ← Gen.projections.gridshift.Generic.one (α := α) self sets kind pass coord'3 way located
  let mut out := t'7
  if (¬ (found_3d = true)) ∧ (¬ (self.model.aux.isEmpty = true)) then
    let t'8 ← Rs.okOr ((Gen.projections.gridshift.find_typed (α := α)) sets self.model.aux out.x out.y) Gen.engine.TransformError.OutsideGrid
    let aux := t'8
    let t'9 ← Gen.projections.gridshift.Generic.one (α := α) self sets self.model.aux Gen.projections.gridshift.Pass.Vertical out way aux
    out := t'9
  return out

def Gen.projections.gridshift.load_names {α : Type} [Num α] (text : String) (open' : (String → (Except Gen.projections.gridshift.Fail (Gen.projections.gridshift.GridSet α)))) : (Except Gen.engine.CreateError (Array (Gen.projections.gridshift.GridSet α))) := do
  let mut sets : (Array (Gen.projections.gridshift.GridSet α)) := #[]
  for raw in Rs.split text (Rs.pChar ',') do
    if raw.isEmpty = true then
      throw (Gen.projections.gridshift.grid_not_found (α := α))
    let (optional, name) := (Option.map (fun (rest : String) => (true, rest)) (Rs.stripPrefix raw (Rs.pChar '@'))).getD (false, raw)
    if name.isEmpty = true then
      throw (Gen.projections.gridshift.grid_not_found (α := α))
    let t'1 := open' name
    match t'1 with
    | .ok set =>
      sets := sets.push set
    | .error Gen.projections.gridshift.Fail.Missing =>
      if (optional = true) then
        pure ()
      else
        match t'1 with
        | .error fail =>
          if (¬ (optional = true)) then
            throw ((Gen.projections.gridshift.as_create (α := α)) fail)
          else
            match t'1 with
            | .error _ =>
              pure ()
            | _ =>
              throw default
        | _ =>
          match t'1 with
          | .error _ =>
            pure ()
          | _ =>
            throw default
    | _ =>
      match t'1 with
      | .error fail =>
        if (¬ (optional = true)) then
          throw ((Gen.projections.gridshift.as_create (α := α)) fail)
        else
          match t'1 with
          | .error _ =>
            pure ()
          | _ =>
            throw default
      | _ =>
        match t'1 with
        | .error _ =>
          pure ()
        | _ =>
          throw default
  return sets

def Gen.projections.gridshift.GridSets.load {α : Type} [Num α] (self : (Gen.projections.gridshift.GridSets α)) : (Except Gen.engine.TransformError (Array (Gen.projections.gridshift.GridSet α))) :=
  Except.mapError (fun (_ : Gen.engine.CreateError) => Gen.engine.TransformError.NetworkUnavailable) ((Gen.network.with_context (α := α)) self.network (fun (_ : Unit) => (Gen.projections.gridshift.load_names (α := α)) self.grids self.open') : (Except Gen.engine.CreateError (Array (Gen.projections.gridshift.GridSet α))))

def Gen.projections.gridshift.GridSets.current' {α : Type} [Num α] (self : (Gen.projections.gridshift.GridSets α)) : (Except Gen.engine.TransformError (Array (Gen.projections.gridshift.GridSet α))) := do
  let read : (Option (Array (Gen.projections.gridshift.GridSet α))) := (.ok self.current : Except Unit _).toOption.getD default
  match read with
  | some sets =>
    return sets
  | _ =>
    pure ()
  let mut slot : (Option (Array (Gen.projections.gridshift.GridSet α))) := (.ok self.current : Except Unit _).toOption.getD default
  match slot with
  | some sets =>
    return sets
  | _ =>
    pure ()
  let t'5 ← Gen.projections.gridshift.GridSets.load (α := α) self
  let sets := t'5
  slot := some sets
  return sets

def Gen.projections.gridshift.GridSets.reload {α : Type} [Num α] (self : (Gen.projections.gridshift.GridSets α)) : (Except Gen.engine.TransformError Unit) := do
  let mut slot : (Option (Array (Gen.projections.gridshift.GridSet α))) := (.ok self.current : Except Unit _).toOption.getD default
  slot := none
  let t'1 ← Gen.projections.gridshift.GridSets.load (α := α) self
  let sets := t'1
  slot := some sets
  return ()

def Gen.projections.gridshift.with_reloads {α : Type} [Num α] {T' : Type} [Inhabited T'] (grids : (Gen.projections.gridshift.GridSets α)) (body : ((Array (Gen.projections.gridshift.GridSet α)) → (Except Gen.engine.TransformError T'))) : (Except Gen.engine.TransformError T') := do
  for _ in Rs.rangeI (0 : Int) (Gen.projections.gridshift.MAX_RELOADS (α := α) : Int) do
    let t'1 ← Gen.projections.gridshift.GridSets.current' (α := α) grids
    let sets := t'1
    let (answer, changed) := ((Gen.projections.gridshift.tiles.with_tiles_watch (α := α)) (fun (_ : Unit) => body sets) : ((Except Gen.engine.TransformError T') × Bool))
    if ¬ (changed = true) then
      return (← answer)
    let t'2 ← Gen.projections.gridshift.GridSets.reload (α := α) grids
  throw Gen.engine.TransformError.NetworkUnavailable

def Gen.projections.gridshift.Generic.forward {α : Type} [Num α] (self : (Gen.projections.gridshift.Generic α)) (coord : (Gen.engine.Coord α)) : (Except Gen.engine.TransformError (Gen.engine.Coord α)) := do
  let t'1 ← ((Gen.projections.gridshift.with_reloads (α := α)) self.sets (fun (sets : (Array (Gen.projections.gridshift.GridSet α))) => Gen.projections.gridshift.Generic.apply (α := α) self sets coord Gen.projections.gridshift.Way.Forward) : (Except Gen.engine.TransformError (Gen.engine.Coord α)))
  let mut out := t'1
  out := ({ out with x := out.x + self.model.offset_x } : (Gen.engine.Coord α))
  out := ({ out with y := out.y + self.model.offset_y } : (Gen.engine.Coord α))
  return out

def Gen.projections.gridshift.Generic.input_kind {α : Type} [Num α] (self : (Gen.projections.gridshift.Generic α)) : Gen.engine.IoKind :=
  if self.model.space = Gen.projections.gridshift.Domain.Projected then Gen.engine.IoKind.Projected else Gen.engine.IoKind.Angular

def Gen.projections.gridshift.Generic.inverse {α : Type} [Num α] (self : (Gen.projections.gridshift.Generic α)) (coord : (Gen.engine.Coord α)) : (Except Gen.engine.TransformError (Gen.engine.Coord α)) := do
  let mut coord := coord
  coord := ({ coord with x := coord.x - self.model.offset_x } : (Gen.engine.Coord α))
  coord := ({ coord with y := coord.y - self.model.offset_y } : (Gen.engine.Coord α))
  ((Gen.projections.gridshift.with_reloads (α := α)) self.sets (fun (sets : (Array (Gen.projections.gridshift.GridSet α))) => Gen.projections.gridshift.Generic.apply (α := α) self sets coord Gen.projections.gridshift.Way.Inverse) : (Except Gen.engine.TransformError (Gen.engine.Coord α)))

def Gen.projections.gridshift.Generic.output_kind {α : Type} [Num α] (self : (Gen.projections.gridshift.Generic α)) : Gen.engine.IoKind :=
  Gen.projections.gridshift.Generic.input_kind (α := α) self

def Gen.projections.gridshift.Generic.toStep {α : Type} [Num α] (self : (Gen.projections.gridshift.Generic α)) : (Gen.engine.Step α) :=
  let base : (Gen.engine.Step α) := { (default : (Gen.engine.Step α)) with forward := Gen.projections.gridshift.Generic.forward (α := α) self, inverse := Gen.projections.gridshift.Generic.inverse (α := α) self, input_kind := Gen.projections.gridshift.Generic.input_kind (α := α) self, output_kind := Gen.projections.gridshift.Generic.output_kind (α := α) self, distance_ellipsoid := Gen.projections.gridshift.Generic.distance_ellipsoid (α := α) self }
  { base with angular_input_forward := Gen.engine.Step.angular_input_forward' (α := α) base, angular_output_forward := Gen.engine.Step.angular_output_forward' (α := α) base, degree_input_forward := Gen.engine.Step.degree_input_forward' (α := α) base, degree_output_forward := Gen.engine.Step.degree_output_forward' (α := α) base, pipeline_failure := Gen.engine.Step.pipeline_failure' (α := α) base, output_to_metre := Gen.engine.Step.output_to_metre' (α := α) base, unit_projection := Gen.engine.Step.unit_projection' (α := α) base, computes_height := Gen.engine.Step.computes_height' (α := α) base, needs_pipeline_stack := Gen.engine.Step.needs_pipeline_stack' (α := α) base, affine := Gen.engine.Step.affine' (α := α) base, stack_op := Gen.engine.Step.stack_op' (α := α) base, forward_in_pipeline := Gen.engine.Step.forward_in_pipeline' (α := α) base, inverse_in_pipeline := Gen.engine.Step.inverse_in_pipeline' (α := α) base, forward_batch := Gen.engine.Step.forward_batch' (α := α) base, inverse_batch := Gen.engine.Step.inverse_batch' (α := α) base }

structure Gen.projections.gridshift.Horizontal (α : Type) where
  sets : (Gen.projections.gridshift.GridSets α)
  t_epoch : α
  t_final : α
  a : α
  es : α
deriving Inhabited

def Gen.projections.gridshift.Horizontal.distance_ellipsoid {α : Type} [Num α] (self : (Gen.projections.gridshift.Horizontal α)) : (α × α) :=
  (self.a, self.es)

opaque Gen.projections.gridshift.Horizontal.apply {α : Type} [Num α] (a0 : (Gen.projections.gridshift.Horizontal α)) (a1 : (Array (Gen.projections.gridshift.GridSet α))) (a2 : (Gen.engine.Coord α)) (a3 : Gen.projections.gridshift.Way) : (Except Gen.engine.TransformError (Gen.engine.Coord α))

def Gen.projections.gridshift.Horizontal.forward {α : Type} [Num α] (self : (Gen.projections.gridshift.Horizontal α)) (coord : (Gen.engine.Coord α)) : (Except Gen.engine.TransformError (Gen.engine.Coord α)) := do
  if ¬ (((Gen.projections.gridshift.in_window (α := α)) self.t_final self.t_epoch coord.t) = true) then
    return coord
  ((Gen.projections.gridshift.with_reloads (α := α)) self.sets (fun (sets : (Array (Gen.projections.gridshift.GridSet α))) => Gen.projections.gridshift.Horizontal.apply (α := α) self sets coord Gen.projections.gridshift.Way.Forward) : (Except Gen.engine.TransformError (Gen.engine.Coord α)))

def Gen.projections.gridshift.Horizontal.input_kind {α : Type} [Num α] (self : (Gen.projections.gridshift.Horizontal α)) : Gen.engine.IoKind :=
  Gen.engine.IoKind.Angular

def Gen.projections.gridshift.Horizontal.inverse {α : Type} [Num α] (self : (Gen.projections.gridshift.Horizontal α)) (coord : (Gen.engine.Coord α)) : (Except Gen.engine.TransformError (Gen.engine.Coord α)) := do
  if ¬ (((Gen.projections.gridshift.in_window (α := α)) self.t_final self.t_epoch coord.t) = true) then
    return coord
  ((Gen.projections.gridshift.with_reloads (α := α)) self.sets (fun (sets : (Array (Gen.projections.gridshift.GridSet α))) => Gen.projections.gridshift.Horizontal.apply (α := α) self sets coord Gen.projections.gridshift.Way.Inverse) : (Except Gen.engine.TransformError (Gen.engine.Coord α)))

def Gen.projections.gridshift.Horizontal.output_kind {α : Type} [Num α] (self : (Gen.projections.gridshift.Horizontal α)) : Gen.engine.IoKind :=
  Gen.engine.IoKind.Angular

def Gen.projections.gridshift.Horizontal.toStep {α : Type} [Num α] (self : (Gen.projections.gridshift.Horizontal α)) : (Gen.engine.Step α) :=
  let base : (Gen.engine.Step α) := { (default : (Gen.engine.Step α)) with forward := Gen.projections.gridshift.Horizontal.forward (α := α) self, inverse := Gen.projections.gridshift.Horizontal.inverse (α := α) self, input_kind := Gen.projections.gridshift.Horizontal.input_kind (α := α) self, output_kind := Gen.projections.gridshift.Horizontal.output_kind (α := α) self, distance_ellipsoid := Gen.projections.gridshift.Horizontal.distance_ellipsoid (α := α) self }
  { base with angular_input_forward := Gen.engine.Step.angular_input_forward' (α := α) base, angular_output_forward := Gen.engine.Step.angular_output_forward' (α := α) base, degree_input_forward := Gen.engine.Step.degree_input_forward' (α := α) base, degree_output_forward := Gen.engine.Step.degree_output_forward' (α := α) base, pipeline_failure := Gen.engine.Step.pipeline_failure' (α := α) base, output_to_metre := Gen.engine.Step.output_to_metre' (α := α) base, unit_projection := Gen.engine.Step.unit_projection' (α := α) base, computes_height := Gen.engine.Step.computes_height' (α := α) base, needs_pipeline_stack := Gen.engine.Step.needs_pipeline_stack' (α := α) base, affine := Gen.engine.Step.affine' (α := α) base, stack_op := Gen.engine.Step.stack_op' (α := α) base, forward_in_pipeline := Gen.engine.Step.forward_in_pipeline' (α := α) base, inverse_in_pipeline := Gen.engine.Step.inverse_in_pipeline' (α := α) base, forward_batch := Gen.engine.Step.forward_batch' (α := α) base, inverse_batch := Gen.engine.Step.inverse_batch' (α := α) base }

structure Gen.projections.gridshift.Vertical (α : Type) where
  sets : (Gen.projections.gridshift.GridSets α)
  multiplier : α
  t_epoch : α
  t_final : α
  a : α
  es : α
deriving Inhabited

def Gen.projections.gridshift.Vertical.distance_ellipsoid {α : Type} [Num α] (self : (Gen.projections.gridshift.Vertical α)) : (α × α) :=
  (self.a, self.es)

def Gen.projections.gridshift.GridSet.locate {α : Type} [Num α] (self : (Gen.projections.gridshift.GridSet α)) (x : α) (y : α) (eps_mode : Gen.projections.gridshift.Eps) : (Option Gen.projections.gridshift.Hit) := Id.run do
  if self.null = true then
    return some Gen.projections.gridshift.Hit.Null
  for root in self.roots do
    let eps := match eps_mode with | Gen.projections.gridshift.Eps.Horizontal => Gen.projections.gridshift.Extent.epsilon (α := α) (Rs.idx self.nodes root).extent | Gen.projections.gridshift.Eps.Strict => (0.0 : α)
    if ((Gen.projections.gridshift.point_in (α := α)) (Rs.idx self.nodes root).extent x y eps) = true then
      return some (Gen.projections.gridshift.Hit.Grid (Gen.projections.gridshift.GridSet.deepest (α := α) self root x y eps_mode))
  return none

def Gen.projections.gridshift.find_vertical {α : Type} [Num α] (sets : (Array (Gen.projections.gridshift.GridSet α))) (x : α) (y : α) : (Option (Gen.projections.gridshift.Located α)) := Id.run do
  for set in sets do
    match Gen.projections.gridshift.GridSet.locate (α := α) set x y Gen.projections.gridshift.Eps.Strict with
    | some hit =>
      return some (match hit with | Gen.projections.gridshift.Hit.Null => Gen.projections.gridshift.Located.Null | Gen.projections.gridshift.Hit.Grid id' => Gen.projections.gridshift.Located.At set id')
    | _ =>
      pure ()
  return none

def Gen.projections.gridshift.Node.nodata_value {α : Type} [Num α] (self : (Gen.projections.gridshift.Node α)) (value : α) : Bool :=
  ((Option.map (fun (nodata : α) => decide ((decide (Num.eq value nodata)) = true)) self.nodata).getD false) || (Num.isNan value)

def Gen.projections.gridshift.Node.value {α : Type} [Num α] (self : (Gen.projections.gridshift.Node α)) (sample : Int) (x : Int) (y : Int) : (Option α) := do
  if ((((x < (0 : Int)) ∨ (y < (0 : Int))) ∨ (x ≥ self.width)) ∨ (y ≥ self.height)) ∨ (sample ≥ self.spp) then
    return (← none)
  let y_tiff := if self.bottom_up = true then y else ((self.height - (1 : Int)) - y)
  let t'1 ← (if 0 ≤ x ∧ x ≤ (2 ^ 64 - 1) then Except.ok x else Except.error ()).toOption
  let x_us := t'1
  let t'2 ← (if 0 ≤ y_tiff ∧ y_tiff ≤ (2 ^ 64 - 1) then Except.ok y_tiff else Except.error ()).toOption
  let y_us := t'2
  let t'3 ← (if 0 ≤ self.width ∧ self.width ≤ (2 ^ 64 - 1) then Except.ok self.width else Except.error ()).toOption
  let width := t'3
  let t'4 ← Gen.projections.gridshift.tiles.Samples.get (α := α) self.samples x_us y_us sample width self.spp
  let raw := t'4
  if ((Option.map (fun (nodata : α) => decide ((decide (Num.eq raw nodata)) = true)) self.nodata).getD false) = true then
    return (← some raw)
  match Rs.getO self.scale sample with
  | some scale =>
    let offset := (Rs.getO self.offset sample).getD (0.0 : α)
    return (← some ((Gen.projections.gridshift.f32_from_f64 (α := α)) ((raw * scale) + offset)))
  | _ =>
    pure ()
  some raw

def Gen.projections.gridshift.bilinear_sample {α : Type} [Num α] (node : (Gen.projections.gridshift.Node α)) (sample : Int) (lon : α) (lat : α) : (Except Gen.engine.TransformError α) := do
  let extent := node.extent
  if ¬ (extent.geographic = true) then
    throw Gen.engine.TransformError.OutsideGrid
  let width := (Num.ofInt node.width : α)
  let mut grid_x := (lon - extent.west) * extent.inv_x
  if lon < extent.west then
    grid_x := if (Gen.projections.gridshift.Extent.full_world (α := α) extent) = true then ((Gen.projections.gridshift.wrap_mod (α := α)) grid_x width) else (((lon + (Rs.tau : α)) - extent.west) * extent.inv_x)
  else
    if lon > extent.east then
      grid_x := if (Gen.projections.gridshift.Extent.full_world (α := α) extent) = true then ((Gen.projections.gridshift.wrap_mod (α := α)) grid_x width) else (((lon - (Rs.tau : α)) - extent.west) * extent.inv_x)
  let grid_y := (lat - extent.south) * extent.inv_y
  let ix := (Gen.projections.gridshift.floor_i32 (α := α)) grid_x
  let iy := (Gen.projections.gridshift.floor_i32 (α := α)) grid_y
  if (((ix < (0 : Int)) ∨ (ix ≥ node.width)) ∨ (iy < (0 : Int))) ∨ (iy ≥ node.height) then
    throw Gen.engine.TransformError.OutsideGrid
  let fx := grid_x - (Num.ofInt ix : α)
  let fy := grid_y - (Num.ofInt iy : α)
  let ix2 := if (ix + (1 : Int)) ≥ node.width then (if (Gen.projections.gridshift.Extent.full_world (α := α) extent) = true then (0 : Int) else (node.width - (1 : Int))) else (ix + (1 : Int))
  let iy2 := if (iy + (1 : Int)) ≥ node.height then (node.height - (1 : Int)) else (iy + (1 : Int))
  let read := fun x y => Rs.okOr (Gen.projections.gridshift.Node.value (α := α) node sample x y) Gen.engine.TransformError.OutsideGrid
  let t'1 ← read ix iy
  let a := t'1
  let t'2 ← read ix2 iy
  let b := t'2
  let t'3 ← read ix iy2
  let c := t'3
  let t'4 ← read ix2 iy2
  let d := t'4
  let valid := fun (value : α) => !(Gen.projections.gridshift.Node.nodata_value (α := α) node value)
  let corners := #[(a, valid a), (b, valid b), (c, valid c), (d, valid d)]
  let count := Int.ofNat (corners.filter (fun ((_, ok) : (α × Bool)) => ok)).size
  if count = (0 : Int) then
    throw Gen.engine.TransformError.OutsideGrid
  let xy := fx * fy
  let weights := #[(((1.0 : α) - fx) - fy) + xy, fx - xy, fy - xy, xy]
  let values := #[a, b, c, d]
  if count = (4 : Int) then
    let mut sum := (0.0 : α)
    for index in Rs.rangeI (0 : Int) (4 : Int) do
      sum := sum + ((Rs.idx values index) * (Rs.idx weights index))
    return sum
  let mut sum := (0.0 : α)
  let mut weight := (0.0 : α)
  for index in Rs.rangeI (0 : Int) (4 : Int) do
    if (Rs.idx corners index).2 = true then
      sum := sum + ((Rs.idx values index) * (Rs.idx weights index))
      weight := weight + (Rs.idx weights index)
  if Num.eq weight (0.0 : α) then
    throw Gen.engine.TransformError.OutsideGrid
  return sum / weight

def Gen.projections.gridshift.v_sample {α : Type} [Num α] (node : (Gen.projections.gridshift.Node α)) (lon : α) (lat : α) : (Except Gen.engine.TransformError α) :=
  (Gen.projections.gridshift.bilinear_sample (α := α)) node (node.vertical.getD (0 : Int)) lon lat

def Gen.projections.gridshift.Vertical.shift {α : Type} [Num α] (self : (Gen.projections.gridshift.Vertical α)) (sets : (Array (Gen.projections.gridshift.GridSet α))) (coord : (Gen.engine.Coord α)) (way : Gen.projections.gridshift.Way) : (Except Gen.engine.TransformError (Gen.engine.Coord α)) := do
  let inverse := match way with | Gen.projections.gridshift.Way.Inverse => true | _ => false
  if ¬ (((Gen.projections.gridshift.in_window (α := α)) self.t_final self.t_epoch coord.t) = true) then
    return coord
  let t'1 ← (Gen.projections.gridshift.geographic_in (α := α)) coord
  let coord'2 := t'1
  if sets.isEmpty = true then
    return coord'2
  let some located := (Gen.projections.gridshift.find_vertical (α := α)) sets coord'2.x coord'2.y
    | throw Gen.engine.TransformError.OutsideGrid
  let Gen.projections.gridshift.Located.At set id' := located
    | return coord'2
  let t'3 ← (Gen.projections.gridshift.v_sample (α := α)) (Rs.idx set.nodes id') coord'2.x coord'2.y
  let value := t'3 * self.multiplier
  let z := if inverse = true then (coord'2.z - value) else (coord'2.z + value)
  return ({ x := coord'2.x, y := coord'2.y, z := z, t := coord'2.t } : (Gen.engine.Coord α))

def Gen.projections.gridshift.Vertical.transform {α : Type} [Num α] (self : (Gen.projections.gridshift.Vertical α)) (coord : (Gen.engine.Coord α)) (way : Gen.projections.gridshift.Way) : (Except Gen.engine.TransformError (Gen.engine.Coord α)) :=
  ((Gen.projections.gridshift.with_reloads (α := α)) self.sets (fun (sets : (Array (Gen.projections.gridshift.GridSet α))) => Gen.projections.gridshift.Vertical.shift (α := α) self sets coord way) : (Except Gen.engine.TransformError (Gen.engine.Coord α)))

def Gen.projections.gridshift.Vertical.forward {α : Type} [Num α] (self : (Gen.projections.gridshift.Vertical α)) (coord : (Gen.engine.Coord α)) : (Except Gen.engine.TransformError (Gen.engine.Coord α)) :=
  Gen.projections.gridshift.Vertical.transform (α := α) self coord Gen.projections.gridshift.Way.Forward

def Gen.projections.gridshift.Vertical.input_kind {α : Type} [Num α] (self : (Gen.projections.gridshift.Vertical α)) : Gen.engine.IoKind :=
  Gen.engine.IoKind.Angular

def Gen.projections.gridshift.Vertical.inverse {α : Type} [Num α] (self : (Gen.projections.gridshift.Vertical α)) (coord : (Gen.engine.Coord α)) : (Except Gen.engine.TransformError (Gen.engine.Coord α)) :=
  Gen.projections.gridshift.Vertical.transform (α := α) self coord Gen.projections.gridshift.Way.Inverse

def Gen.projections.gridshift.Vertical.output_kind {α : Type} [Num α] (self : (Gen.projections.gridshift.Vertical α)) : Gen.engine.IoKind :=
  Gen.engine.IoKind.Angular

def Gen.projections.gridshift.Vertical.toStep {α : Type} [Num α] (self : (Gen.projections.gridshift.Vertical α)) : (Gen.engine.Step α) :=
  let base : (Gen.engine.Step α) := { (default : (Gen.engine.Step α)) with forward := Gen.projections.gridshift.Vertical.forward (α := α) self, inverse := Gen.projections.gridshift.Vertical.inverse (α := α) self, input_kind := Gen.projections.gridshift.Vertical.input_kind (α := α) self, output_kind := Gen.projections.gridshift.Vertical.output_kind (α := α) self, distance_ellipsoid := Gen.projections.gridshift.Vertical.distance_ellipsoid (α := α) self }
  { base with angular_input_forward := Gen.engine.Step.angular_input_forward' (α := α) base, angular_output_forward := Gen.engine.Step.angular_output_forward' (α := α) base, degree_input_forward := Gen.engine.Step.degree_input_forward' (α := α) base, degree_output_forward := Gen.engine.Step.degree_output_forward' (α := α) base, pipeline_failure := Gen.engine.Step.pipeline_failure' (α := α) base, output_to_metre := Gen.engine.Step.output_to_metre' (α := α) base, unit_projection := Gen.engine.Step.unit_projection' (α := α) base, computes_height := Gen.engine.Step.computes_height' (α := α) base, needs_pipeline_stack := Gen.engine.Step.needs_pipeline_stack' (α := α) base, affine := Gen.engine.Step.affine' (α := α) base, stack_op := Gen.engine.Step.stack_op' (α := α) base, forward_in_pipeline := Gen.engine.Step.forward_in_pipeline' (α := α) base, inverse_in_pipeline := Gen.engine.Step.inverse_in_pipeline' (α := α) base, forward_batch := Gen.engine.Step.forward_batch' (α := α) base, inverse_batch := Gen.engine.Step.inverse_batch' (α := α) base }

structure Gen.projections.gridshift.XyzShift (α : Type) where
  sets : (Gen.projections.gridshift.GridSets α)
  grid_ref_is_input : Bool
  multiplier : α
  earth : (Gen.ellipsoid.Ellipsoid α)
  a : α
  es : α
deriving Inhabited

def Gen.projections.gridshift.XyzShift.distance_ellipsoid {α : Type} [Num α] (self : (Gen.projections.gridshift.XyzShift α)) : (α × α) :=
  (self.a, self.es)

def Gen.projections.gridshift.XyzShift.iteration {α : Type} [Num α] (self : (Gen.projections.gridshift.XyzShift α)) (way : Gen.projections.gridshift.Way) : Gen.projections.gridshift.XyzIteration :=
  (let iterate := match way with | Gen.projections.gridshift.Way.Forward => !self.grid_ref_is_input | Gen.projections.gridshift.Way.Inverse => self.grid_ref_is_input; if iterate = true then Gen.projections.gridshift.XyzIteration.Iterative else Gen.projections.gridshift.XyzIteration.Direct)

def Gen.projections.gridshift.find_horizontal {α : Type} [Num α] (sets : (Array (Gen.projections.gridshift.GridSet α))) (x : α) (y : α) : (Option (Gen.projections.gridshift.Located α)) := Id.run do
  for set in sets do
    match Gen.projections.gridshift.GridSet.locate (α := α) set x y Gen.projections.gridshift.Eps.Horizontal with
    | some hit =>
      return some (match hit with | Gen.projections.gridshift.Hit.Null => Gen.projections.gridshift.Located.Null | Gen.projections.gridshift.Hit.Grid id' => Gen.projections.gridshift.Located.At set id')
    | _ =>
      pure ()
  return none

def Gen.projections.gridshift.translation_bands {α : Type} [Num α] (node : (Gen.projections.gridshift.Node α)) : (Int × Int × Int) := Id.run do
  let mut x_band := (0 : Int)
  let mut y_band := (1 : Int)
  let mut z_band := (2 : Int)
  for band in Rs.rangeI (0 : Int) node.spp do
    match Gen.projections.gridshift.Node.own_meta (α := α) node ((Gen.projections.gridshift.i32_band (α := α)) band) "DESCRIPTION" with
    | "x_translation" =>
      x_band := band
    | "y_translation" =>
      y_band := band
    | "z_translation" =>
      z_band := band
    | _ =>
      pure ()
  return (x_band, y_band, z_band)

def Gen.projections.gridshift.grid_delta {α : Type} [Num α] (shift : (Gen.projections.gridshift.XyzShift α)) (sets : (Array (Gen.projections.gridshift.GridSet α))) (lam : α) (phi : α) : (Except Gen.engine.TransformError (α × α × α)) := do
  let some located := (Gen.projections.gridshift.find_horizontal (α := α)) sets lam phi
    | throw Gen.engine.TransformError.OutsideGrid
  let Gen.projections.gridshift.Located.At set id' := located
    | return ((0.0 : α), (0.0 : α), (0.0 : α))
  let node := Rs.idx set.nodes id'
  let (x_band, y_band, z_band) := (Gen.projections.gridshift.translation_bands (α := α)) node
  let scale := shift.multiplier
  let t'1 ← (Gen.projections.gridshift.bilinear_sample (α := α)) node x_band lam phi
  let t'2 ← (Gen.projections.gridshift.bilinear_sample (α := α)) node y_band lam phi
  let t'3 ← (Gen.projections.gridshift.bilinear_sample (α := α)) node z_band lam phi
  return (t'1 * scale, t'2 * scale, t'3 * scale)

def Gen.projections.gridshift.direct_xyz {α : Type} [Num α] (shift : (Gen.projections.gridshift.XyzShift α)) (sets : (Array (Gen.projections.gridshift.GridSet α))) (coord : (Gen.engine.Coord α)) (factor : α) : (Except Gen.engine.TransformError (Gen.engine.Coord α)) := do
  let mut coord := coord
  let (lam, phi, _) := (Gen.engine.cartesian_to_geodetic (α := α)) shift.earth coord.x coord.y coord.z
  let t'1 ← (Gen.projections.gridshift.grid_delta (α := α)) shift sets lam phi
  let (dx, dy, dz) := t'1
  coord := ({ coord with x := coord.x + (factor * dx) } : (Gen.engine.Coord α))
  coord := ({ coord with y := coord.y + (factor * dy) } : (Gen.engine.Coord α))
  coord := ({ coord with z := coord.z + (factor * dz) } : (Gen.engine.Coord α))
  return coord

def Gen.projections.gridshift.iterative_xyz {α : Type} [Num α] (shift : (Gen.projections.gridshift.XyzShift α)) (sets : (Array (Gen.projections.gridshift.GridSet α))) (input : (Gen.engine.Coord α)) (factor : α) : (Except Gen.engine.TransformError (Gen.engine.Coord α)) := do
  let mut point := input
  for _ in Rs.rangeI (0 : Int) (10 : Int) do
    let (lam, phi, _) := (Gen.engine.cartesian_to_geodetic (α := α)) shift.earth point.x point.y point.z
    let t'1 ← (Gen.projections.gridshift.grid_delta (α := α)) shift sets lam phi
    let (dx, dy, dz) := t'1
    let dx'2 := factor * dx
    let dy'3 := factor * dy
    let dz'4 := factor * dz
    let err := ((Num.powi ((point.x - input.x) - dx'2) (2 : Int)) + (Num.powi ((point.y - input.y) - dy'3) (2 : Int))) + (Num.powi ((point.z - input.z) - dz'4) (2 : Int))
    point := ({ point with x := input.x + dx'2 } : (Gen.engine.Coord α))
    point := ({ point with y := input.y + dy'3 } : (Gen.engine.Coord α))
    point := ({ point with z := input.z + dz'4 } : (Gen.engine.Coord α))
    if err < (1.0e-10 : α) then
      break
  point := ({ point with t := input.t } : (Gen.engine.Coord α))
  return point

def Gen.projections.gridshift.XyzShift.transform {α : Type} [Num α] (self : (Gen.projections.gridshift.XyzShift α)) (coord : (Gen.engine.Coord α)) (factor : α) (how : Gen.projections.gridshift.XyzIteration) : (Except Gen.engine.TransformError (Gen.engine.Coord α)) :=
  ((Gen.projections.gridshift.with_reloads (α := α)) self.sets (fun (sets : (Array (Gen.projections.gridshift.GridSet α))) => match how with | Gen.projections.gridshift.XyzIteration.Iterative => (Gen.projections.gridshift.iterative_xyz (α := α)) self sets coord factor | Gen.projections.gridshift.XyzIteration.Direct => (Gen.projections.gridshift.direct_xyz (α := α)) self sets coord factor) : (Except Gen.engine.TransformError (Gen.engine.Coord α)))

def Gen.projections.gridshift.XyzShift.forward {α : Type} [Num α] (self : (Gen.projections.gridshift.XyzShift α)) (coord : (Gen.engine.Coord α)) : (Except Gen.engine.TransformError (Gen.engine.Coord α)) :=
  Gen.projections.gridshift.XyzShift.transform (α := α) self coord (1.0 : α) (Gen.projections.gridshift.XyzShift.iteration (α := α) self Gen.projections.gridshift.Way.Forward)

def Gen.projections.gridshift.XyzShift.input_kind {α : Type} [Num α] (self : (Gen.projections.gridshift.XyzShift α)) : Gen.engine.IoKind :=
  Gen.engine.IoKind.Cartesian

def Gen.projections.gridshift.XyzShift.inverse {α : Type} [Num α] (self : (Gen.projections.gridshift.XyzShift α)) (coord : (Gen.engine.Coord α)) : (Except Gen.engine.TransformError (Gen.engine.Coord α)) :=
  Gen.projections.gridshift.XyzShift.transform (α := α) self coord (-1.0 : α) (Gen.projections.gridshift.XyzShift.iteration (α := α) self Gen.projections.gridshift.Way.Inverse)

def Gen.projections.gridshift.XyzShift.output_kind {α : Type} [Num α] (self : (Gen.projections.gridshift.XyzShift α)) : Gen.engine.IoKind :=
  Gen.engine.IoKind.Cartesian

def Gen.projections.gridshift.XyzShift.toStep {α : Type} [Num α] (self : (Gen.projections.gridshift.XyzShift α)) : (Gen.engine.Step α) :=
  let base : (Gen.engine.Step α) := { (default : (Gen.engine.Step α)) with forward := Gen.projections.gridshift.XyzShift.forward (α := α) self, inverse := Gen.projections.gridshift.XyzShift.inverse (α := α) self, input_kind := Gen.projections.gridshift.XyzShift.input_kind (α := α) self, output_kind := Gen.projections.gridshift.XyzShift.output_kind (α := α) self, distance_ellipsoid := Gen.projections.gridshift.XyzShift.distance_ellipsoid (α := α) self }
  { base with angular_input_forward := Gen.engine.Step.angular_input_forward' (α := α) base, angular_output_forward := Gen.engine.Step.angular_output_forward' (α := α) base, degree_input_forward := Gen.engine.Step.degree_input_forward' (α := α) base, degree_output_forward := Gen.engine.Step.degree_output_forward' (α := α) base, pipeline_failure := Gen.engine.Step.pipeline_failure' (α := α) base, output_to_metre := Gen.engine.Step.output_to_metre' (α := α) base, unit_projection := Gen.engine.Step.unit_projection' (α := α) base, computes_height := Gen.engine.Step.computes_height' (α := α) base, needs_pipeline_stack := Gen.engine.Step.needs_pipeline_stack' (α := α) base, affine := Gen.engine.Step.affine' (α := α) base, stack_op := Gen.engine.Step.stack_op' (α := α) base, forward_in_pipeline := Gen.engine.Step.forward_in_pipeline' (α := α) base, inverse_in_pipeline := Gen.engine.Step.inverse_in_pipeline' (α := α) base, forward_batch := Gen.engine.Step.forward_batch' (α := α) base, inverse_batch := Gen.engine.Step.inverse_batch' (α := α) base }

def Gen.projections.gridshift.GridSets.new {α : Type} [Num α] (grids : String) (open' : (String → (Except Gen.projections.gridshift.Fail (Gen.projections.gridshift.GridSet α)))) (sets : (Array (Gen.projections.gridshift.GridSet α))) : (Gen.projections.gridshift.GridSets α) :=
  ({ grids := grids, open' := open', network := Gen.network.context (α := α), current := some sets } : (Gen.projections.gridshift.GridSets α))

def Gen.projections.gridshift.classify {α : Type} [Num α] (sets : (Array (Gen.projections.gridshift.GridSet α))) : (Except Gen.engine.CreateError (Gen.projections.gridshift.Model α)) := do
  let mut has_h := false
  let mut has_3d := false
  let mut has_ellip := false
  let mut has_v2v := false
  let mut has_g2v := false
  let mut offset_x : String := ""
  let mut offset_y : String := ""
  let mut count := (0 : Int)
  let mut projected := false
  for set in sets do
    if set.null = true then
      continue
    for root in set.roots do
      count := count + (1 : Int)
      match Gen.projections.gridshift.GridSet.kind_of (α := α) set root with
      | "HORIZONTAL_OFFSET" =>
        has_h := true
      | "GEOGRAPHIC_3D_OFFSET" =>
        has_3d := true
      | "ELLIPSOIDAL_HEIGHT_OFFSET" =>
        has_ellip := true
      | "VERTICAL_OFFSET_VERTICAL_TO_VERTICAL" =>
        has_v2v := true
      | "VERTICAL_OFFSET_GEOGRAPHIC_TO_VERTICAL" =>
        has_g2v := true
      | "" =>
        throw ((Gen.engine.CreateError.file (α := α)) "Missing TYPE metadata item in grid(s).")
      | _ =>
        throw ((Gen.engine.CreateError.file (α := α)) "Unhandled value for TYPE metadata item in grid(s).")
      if offset_x.isEmpty = true then
        offset_x := Gen.projections.gridshift.GridSet.meta_of (α := α) set root (0 : Int) "constant_offset"
      if offset_y.isEmpty = true then
        offset_y := Gen.projections.gridshift.GridSet.meta_of (α := α) set root (1 : Int) "constant_offset"
      projected := !(Rs.idx set.nodes root).extent.geographic
  if ((¬ (offset_x.isEmpty = true)) ∨ (¬ (offset_y.isEmpty = true))) ∧ (count > (1 : Int)) then
    throw ((Gen.engine.CreateError.file (α := α)) "Shift offset found in one grid. Only one grid with shift offset is supported at a time.")
  let verticals := ((if has_ellip then (1 : Int) else 0) + (if has_v2v then (1 : Int) else 0)) + (if has_g2v then (1 : Int) else 0)
  if verticals > (1 : Int) then
    throw ((Gen.engine.CreateError.file (α := α)) "Unsupported mix of grid types.")
  let (main, u_main_is_geog3d) := if has_3d = true then ("GEOGRAPHIC_3D_OFFSET", true) else (if ¬ (has_h = true) then (if has_ellip = true then ("ELLIPSOIDAL_HEIGHT_OFFSET", false) else (if has_g2v = true then ("VERTICAL_OFFSET_GEOGRAPHIC_TO_VERTICAL", false) else (if has_v2v = true then ("VERTICAL_OFFSET_VERTICAL_TO_VERTICAL", false) else ("", false)))) else ("HORIZONTAL_OFFSET", false))
  let aux := if has_h = true then (if has_ellip = true then "ELLIPSOIDAL_HEIGHT_OFFSET" else (if has_g2v = true then "VERTICAL_OFFSET_GEOGRAPHIC_TO_VERTICAL" else (if has_v2v = true then "VERTICAL_OFFSET_VERTICAL_TO_VERTICAL" else ""))) else ""
  let t'1 ← (Gen.projections.gridshift.parse_offset (α := α)) offset_x
  let offset_x'2 := t'1
  let t'3 ← (Gen.projections.gridshift.parse_offset (α := α)) offset_y
  let offset_y'4 := t'3
  return ({ main := main, aux := aux, mix := ({ geog3d := has_3d, horizontal := has_h } : Gen.projections.gridshift.GridMix), offset_x := offset_x'2, offset_y := offset_y'4, interpolation := Gen.projections.gridshift.Interp.FromGrid, height := Gen.projections.gridshift.Height.Keep, space := if projected = true then Gen.projections.gridshift.Domain.Projected else Gen.projections.gridshift.Domain.Geographic } : (Gen.projections.gridshift.Model α))

def Gen.projections.gridshift.GridSet.release_files {α : Type} [Num α] (self : (Gen.projections.gridshift.GridSet α)) : Unit := Id.run do
  for node in self.nodes do
    match node.samples with
    | Gen.projections.gridshift.tiles.Samples.Lazy lazy =>
      pure ()
    | _ =>
      pure ()
  return ()

def Gen.projections.gridshift.load_all {α : Type} [Num α] (text : String) (open' : (String → (Except Gen.projections.gridshift.Fail (Gen.projections.gridshift.GridSet α)))) : (Except Gen.engine.CreateError (Array (Gen.projections.gridshift.GridSet α))) := do
  let t'1 ← (Gen.projections.gridshift.load_names (α := α)) text open'
  let sets := t'1
  if ¬ ((Gen.projections.gridshift.KEEP_OPEN (α := α) : Bool) = true) then
    for set in sets do
      pure ()
  return sets

def Gen.projections.gridshift.GridSet.fresh {α : Type} [Num α] : (Gen.projections.gridshift.GridSet α) :=
  ({ nodes := #[], roots := #[], first_root := none, null := false } : (Gen.projections.gridshift.GridSet α))

def Gen.projections.gridshift.GridSet.find_name {α : Type} [Num α] (self : (Gen.projections.gridshift.GridSet α)) (name : String) (skip : Int) : (Option Int) :=
  (self.nodes.mapIdx fun k x => ((k : Int), x)).findSome? (fun ((index, node) : (Int × (Gen.projections.gridshift.Node α))) => if ((decide (index ≠ skip)) && (decide (node.grid_name = name))) then some index else none)

def Gen.projections.gridshift.GridSet.local_type {α : Type} [Num α] (self : (Gen.projections.gridshift.GridSet α)) (id' : Int) : String :=
  Gen.projections.gridshift.Node.own_meta (α := α) (Rs.idx self.nodes id') (-1 : Int) "TYPE"

partial def Gen.projections.gridshift.GridSet.nest {α : Type} [Num α] (self : (Gen.projections.gridshift.GridSet α)) (parent : Int) (id' : Int) : (Gen.projections.gridshift.GridSet α) := Id.run do
  let mut self := self
  let extent := (Rs.idx self.nodes id').extent
  let host := (Rs.idx self.nodes parent).children.find? (fun (child : Int) => Gen.projections.gridshift.Extent.contains (α := α) (Rs.idx self.nodes child).extent extent)
  match host with
  | some child =>
    let t'3 := Gen.projections.gridshift.GridSet.nest (α := α) self child id'
    self := t'3
  | _ =>
    self := ({ self with nodes := Rs.setIdx self.nodes parent ({ (Rs.idx self.nodes parent) with children := (Rs.idx self.nodes parent).children.push id' } : (Gen.projections.gridshift.Node α)) } : (Gen.projections.gridshift.GridSet α))
  return self

def Gen.projections.gridshift.GridSet.note_root {α : Type} [Num α] (self : (Gen.projections.gridshift.GridSet α)) (id' : Int) : (Gen.projections.gridshift.GridSet α) := Id.run do
  let mut self := self
  if self.first_root.isNone = true then
    self := ({ self with first_root := some id' } : (Gen.projections.gridshift.GridSet α))
  return self

def Gen.projections.gridshift.GridSet.insert {α : Type} [Num α] (self : (Gen.projections.gridshift.GridSet α)) (node : (Gen.projections.gridshift.Node α)) (attach : Gen.projections.gridshift.Attach) : (Gen.projections.gridshift.GridSet α) := Id.run do
  let mut self := self
  let mut node := node
  let own_type := Gen.projections.gridshift.Node.own_meta (α := α) node (-1 : Int) "TYPE"
  node := ({ node with inherit := if own_type.isEmpty = true then (self.first_root.filter (fun (root : Int) => !(Gen.projections.gridshift.GridSet.local_type (α := α) self root).isEmpty)) else none } : (Gen.projections.gridshift.Node α))
  let parent := node.parent_name
  let name := node.grid_name
  let id' := Int.ofNat self.nodes.size
  self := ({ self with nodes := self.nodes.push node } : (Gen.projections.gridshift.GridSet α))
  if ¬ (parent.isEmpty = true) then
    match Gen.projections.gridshift.GridSet.find_name (α := α) self parent id' with
    | some pid =>
      let fits := Gen.projections.gridshift.Extent.contains (α := α) (Rs.idx self.nodes pid).extent (Rs.idx self.nodes id').extent
      if ((match attach with | Gen.projections.gridshift.Attach.ParentName => true | _ => false) = true) ∨ (fits = true) then
        self := ({ self with nodes := Rs.setIdx self.nodes pid ({ (Rs.idx self.nodes pid) with children := (Rs.idx self.nodes pid).children.push id' } : (Gen.projections.gridshift.Node α)) } : (Gen.projections.gridshift.GridSet α))
        return self
    | _ =>
      if (match attach with | Gen.projections.gridshift.Attach.ParentName => true | _ => false) = true then
        self := ({ self with roots := self.roots.push id' } : (Gen.projections.gridshift.GridSet α))
        let t'2 := Gen.projections.gridshift.GridSet.note_root (α := α) self id'
        self := t'2
        return self
  else
    if ¬ (name.isEmpty = true) then
      self := ({ self with roots := self.roots.push id' } : (Gen.projections.gridshift.GridSet α))
      let t'4 := Gen.projections.gridshift.GridSet.note_root (α := α) self id'
      self := t'4
      return self
  let kind := Gen.projections.gridshift.Node.own_meta (α := α) (Rs.idx self.nodes id') (-1 : Int) "TYPE"
  let host := self.roots.find? (fun (root : Int) => ((decide (root ≠ id')) && (kind.isEmpty || (decide ((Gen.projections.gridshift.GridSet.kind_of (α := α) self root) = kind)))) && (Gen.projections.gridshift.Extent.contains (α := α) (Rs.idx self.nodes root).extent (Rs.idx self.nodes id').extent))
  match host with
  | some root =>
    let t'7 := Gen.projections.gridshift.GridSet.nest (α := α) self root id'
    self := t'7
  | _ =>
    self := ({ self with roots := self.roots.push id' } : (Gen.projections.gridshift.GridSet α))
    let t'10 := Gen.projections.gridshift.GridSet.note_root (α := α) self id'
    self := t'10
  return self

def Gen.projections.gridshift.GridSet.null_grid {α : Type} [Num α] : (Gen.projections.gridshift.GridSet α) :=
  ({ nodes := #[], roots := #[], first_root := none, null := true } : (Gen.projections.gridshift.GridSet α))

def Gen.projections.gridshift.GridSet.from_ctable2 {α : Type} [Num α] (bytes : (Array Int)) : (Except Gen.projections.gridshift.Fail (Gen.projections.gridshift.GridSet α)) := do
  if ((Int.ofNat bytes.size) < (160 : Int)) ∨ ((Rs.slice bytes (0 : Int) (10 : Int)) ≠ #[(67 : Int), (84 : Int), (65 : Int), (66 : Int), (76 : Int), (69 : Int), (32 : Int), (86 : Int), (50 : Int), (46 : Int)]) then
    throw Gen.projections.gridshift.Fail.Invalid
  let t'1 ← (Gen.projections.gridshift.le_f64 (α := α)) bytes (96 : Int)
  let west := t'1
  let t'2 ← (Gen.projections.gridshift.le_f64 (α := α)) bytes (104 : Int)
  let south := t'2
  let t'3 ← (Gen.projections.gridshift.le_f64 (α := α)) bytes (112 : Int)
  let res_x := t'3
  let t'4 ← (Gen.projections.gridshift.le_f64 (α := α)) bytes (120 : Int)
  let res_y := t'4
  let t'5 ← (Gen.projections.gridshift.le_i32 (α := α)) bytes (128 : Int)
  let width := t'5
  let t'6 ← (Gen.projections.gridshift.le_i32 (α := α)) bytes (132 : Int)
  let height := t'6
  if (((((width ≤ (0 : Int)) ∨ (height ≤ (0 : Int))) ∨ ((Num.abs west) > ((4.0 : α) * (Num.pi : α)))) ∨ ((Num.abs south) > ((Num.pi : α) + (1.0e-5 : α)))) ∨ (res_x ≤ (1.0e-10 : α))) ∨ (res_y ≤ (1.0e-10 : α)) then
    throw Gen.projections.gridshift.Fail.Invalid
  let t'7 ← Rs.okOr ((if 0 ≤ width ∧ width ≤ (2 ^ 64 - 1) then Except.ok width else Except.error ()).toOption.bind (fun (w : Int) => (if 0 ≤ height ∧ height ≤ (2 ^ 64 - 1) then Except.ok height else Except.error ()).toOption.bind (fun (h : Int) => Rs.checkedI 0 (2 ^ 64 - 1) (w * h)))) Gen.projections.gridshift.Fail.Invalid
  let count := t'7
  let t'8 ← Rs.okOr (if (160 : Int) ≤ (Int.ofNat bytes.size) ∧ (Int.ofNat bytes.size) ≤ Int.ofNat bytes.size then some (Rs.slice bytes (160 : Int) (Int.ofNat bytes.size)) else none) Gen.projections.gridshift.Fail.Invalid
  let data := t'8
  let t'9 ← Rs.okOr (Rs.checkedI 0 (2 ^ 64 - 1) (count * (8 : Int))) Gen.projections.gridshift.Fail.Invalid
  let needed := t'9
  if (Int.ofNat data.size) < needed then
    throw Gen.projections.gridshift.Fail.Invalid
  let mut samples : (Array α) := #[]
  for index in Rs.rangeI (0 : Int) count do
    let t'10 ← (Gen.projections.gridshift.le_f32 (α := α)) data (index * (8 : Int))
    samples := samples.push t'10
    let t'11 ← (Gen.projections.gridshift.le_f32 (α := α)) data ((index * (8 : Int)) + (4 : Int))
    samples := samples.push t'11
  let east := west + (res_x * ((Num.ofInt width : α) - (1.0 : α)))
  let north := south + (res_x * ((Num.ofInt height : α) - (1.0 : α)))
  let t'12 ← Except.mapError (fun (() : Unit) => Gen.projections.gridshift.Fail.Invalid) ((Gen.projections.gridshift.Extent.try_new (α := α)) Gen.projections.gridshift.Domain.Geographic west south east north res_x res_y)
  let extent := t'12
  let mut set := Gen.projections.gridshift.GridSet.fresh (α := α)
  let t'14 := Gen.projections.gridshift.GridSet.insert (α := α) set ({ width := width, height := height, extent := extent, bottom_up := true, spp := (2 : Int), samples := Gen.projections.gridshift.tiles.Samples.Flat samples, scale := #[], offset := #[], nodata := none, meta' := #[], grid_name := "", parent_name := "", children := #[], inherit := none, horizontal := some ({ lat := (1 : Int), lon := (0 : Int), to_radian := (1.0 : α), positive_east := false } : (Gen.projections.gridshift.HorizSpec α)), vertical := none } : (Gen.projections.gridshift.Node α)) Gen.projections.gridshift.Attach.Extent
  set := t'14
  if set.roots.isEmpty = true then
    throw Gen.projections.gridshift.Fail.Invalid
  return set

def Gen.projections.gridshift.GridSet.from_ntv2 {α : Type} [Num α] (grids : (Array (Gen.projections.gridshift.ntv2.NtvGrid α))) : (Gen.projections.gridshift.GridSet α) := Id.run do
  let mut set := Gen.projections.gridshift.GridSet.fresh (α := α)
  for grid in grids do
    let spp := (2 : Int)
    let node := ({ width := grid.width, height := grid.height, extent := grid.extent, bottom_up := true, spp := spp, samples := Gen.projections.gridshift.tiles.Samples.Flat grid.samples, scale := #[], offset := #[], nodata := none, meta' := #[], grid_name := grid.grid_name, parent_name := grid.parent_name, children := #[], inherit := none, horizontal := some ({ lat := (0 : Int), lon := (1 : Int), to_radian := (1.0 : α), positive_east := true } : (Gen.projections.gridshift.HorizSpec α)), vertical := none } : (Gen.projections.gridshift.Node α))
    let t'2 := Gen.projections.gridshift.GridSet.insert (α := α) set node Gen.projections.gridshift.Attach.ParentName
    set := t'2
  return set

def Gen.projections.gridshift.GridSet.from_gtx {α : Type} [Num α] (bytes : (Array Int)) : (Except Gen.projections.gridshift.Fail (Gen.projections.gridshift.GridSet α)) := do
  if (Int.ofNat bytes.size) < (40 : Int) then
    throw Gen.projections.gridshift.Fail.Invalid
  let t'1 ← (Gen.projections.gridshift.be_f64 (α := α)) bytes (0 : Int)
  let yorigin := t'1
  let t'2 ← (Gen.projections.gridshift.be_f64 (α := α)) bytes (8 : Int)
  let mut xorigin := t'2
  let t'3 ← (Gen.projections.gridshift.be_f64 (α := α)) bytes (16 : Int)
  let ystep := t'3
  let t'4 ← (Gen.projections.gridshift.be_f64 (α := α)) bytes (24 : Int)
  let xstep := t'4
  let t'5 ← (Gen.projections.gridshift.be_i32 (α := α)) bytes (32 : Int)
  let rows := t'5
  let t'6 ← (Gen.projections.gridshift.be_i32 (α := α)) bytes (36 : Int)
  let columns := t'6
  if (((((columns ≤ (0 : Int)) ∨ (rows ≤ (0 : Int))) ∨ (¬ ((decide ((-360.0 : α) ≤ xorigin) && decide (xorigin ≤ (360.0 : α))) = true))) ∨ (¬ ((decide ((-90.0 : α) ≤ yorigin) && decide (yorigin ≤ (90.0 : α))) = true))) ∨ (xstep ≤ (0.0 : α))) ∨ (ystep ≤ (0.0 : α)) then
    throw Gen.projections.gridshift.Fail.Invalid
  if xorigin ≥ (180.0 : α) then
    xorigin := xorigin - (360.0 : α)
  let t'7 ← Except.mapError (fun (_ : Unit) => Gen.projections.gridshift.Fail.Invalid) (if 0 ≤ columns ∧ columns ≤ (2 ^ 64 - 1) then Except.ok columns else Except.error ())
  let width_us := t'7
  let t'8 ← Except.mapError (fun (_ : Unit) => Gen.projections.gridshift.Fail.Invalid) (if 0 ≤ rows ∧ rows ≤ (2 ^ 64 - 1) then Except.ok rows else Except.error ())
  let height_us := t'8
  let t'9 ← Rs.okOr (Rs.checkedI 0 (2 ^ 64 - 1) (width_us * height_us)) Gen.projections.gridshift.Fail.Invalid
  let count := t'9
  let t'10 ← Rs.okOr (if (40 : Int) ≤ ((40 : Int) + (count * (4 : Int))) ∧ ((40 : Int) + (count * (4 : Int))) ≤ Int.ofNat bytes.size then some (Rs.slice bytes (40 : Int) ((40 : Int) + (count * (4 : Int)))) else none) Gen.projections.gridshift.Fail.Invalid
  let data := t'10
  let mut samples : (Array α) := #[]
  for index in Rs.rangeI (0 : Int) count do
    let t'11 ← (Gen.projections.gridshift.be_f32 (α := α)) data (index * (4 : Int))
    let mut value := t'11
    if (Num.abs (value + (88.8888 : α))) < (1.0e-3 : α) then
      value := (Num.nan : α)
    samples := samples.push value
  let deg := (Num.pi : α) / (180.0 : α)
  let west := xorigin * deg
  let south := yorigin * deg
  let res_x := xstep * deg
  let res_y := ystep * deg
  let east := west + (res_x * ((Num.ofInt columns : α) - (1.0 : α)))
  let north := south + (res_y * ((Num.ofInt rows : α) - (1.0 : α)))
  let t'12 ← Except.mapError (fun (() : Unit) => Gen.projections.gridshift.Fail.Invalid) ((Gen.projections.gridshift.Extent.try_new (α := α)) Gen.projections.gridshift.Domain.Geographic west south east north res_x res_y)
  let extent := t'12
  let mut set := Gen.projections.gridshift.GridSet.fresh (α := α)
  let t'14 := Gen.projections.gridshift.GridSet.insert (α := α) set ({ width := columns, height := rows, extent := extent, bottom_up := true, spp := (1 : Int), samples := Gen.projections.gridshift.tiles.Samples.Flat samples, scale := #[], offset := #[], nodata := some (Num.nan : α), meta' := #[], grid_name := "", parent_name := "", children := #[], inherit := none, horizontal := none, vertical := some (0 : Int) } : (Gen.projections.gridshift.Node α)) Gen.projections.gridshift.Attach.Extent
  set := t'14
  if set.roots.isEmpty = true then
    throw Gen.projections.gridshift.Fail.Invalid
  return set

def Gen.projections.gridshift.sample_raw {α : Type} [Num α] (node : (Gen.projections.gridshift.Node α)) (sample : Int) (x : Int) (y : Int) : (Option α) := do
  let t'1 ← Gen.projections.gridshift.Node.value (α := α) node sample x y
  let value := t'1
  if (Gen.projections.gridshift.Node.nodata_value (α := α) node value) = true then
    return (← none)
  some value

def Gen.projections.gridshift.g_bilinear {α : Type} [Num α] (node : (Gen.projections.gridshift.Node α)) (ix : Int) (iy : Int) (fx : α) (fy : α) (plan : Gen.projections.gridshift.Plan) : (Gen.projections.gridshift.Shift α) := Id.run do
  let take := (fun (sample : Int) => (do
          let t'1 ← (Gen.projections.gridshift.sample_raw (α := α)) node sample ix iy
          let v00 := t'1
          let t'2 ← (Gen.projections.gridshift.sample_raw (α := α)) node sample (ix + (1 : Int)) iy
          let v10 := t'2
          let t'3 ← (Gen.projections.gridshift.sample_raw (α := α)) node sample ix (iy + (1 : Int))
          let v01 := t'3
          let t'4 ← (Gen.projections.gridshift.sample_raw (α := α)) node sample (ix + (1 : Int)) (iy + (1 : Int))
          let v11 := t'4
          some ((Gen.projections.gridshift.bilinear (α := α)) fx fy v00 v10 v01 v11)))
  let mut shift := ({ x := (plan.x.bind take).getD (Num.nan : α), y := (plan.y.bind take).getD (Num.nan : α), z := (plan.z.bind take).getD (0.0 : α) } : (Gen.projections.gridshift.Shift α))
  if plan.x.isNone = true then
    shift := ({ shift with x := (0.0 : α) } : (Gen.projections.gridshift.Shift α))
  if plan.y.isNone = true then
    shift := ({ shift with y := (0.0 : α) } : (Gen.projections.gridshift.Shift α))
  return (Gen.projections.gridshift.finish_shift (α := α)) shift plan

def Gen.projections.gridshift.g_biquad {α : Type} [Num α] (node : (Gen.projections.gridshift.Node α)) (ix : Int) (iy : Int) (fx : α) (fy : α) (plan : Gen.projections.gridshift.Plan) : (Option (Gen.projections.gridshift.Shift α)) := do
  let take := (fun (sample : Int) => (do
          let mut rows := Array.replicate (Int.toNat (3 : Int)) (0.0 : α)
          for row in Rs.rangeI (0 : Int) (3 : Int) do
            let y := iy + row
            let t'1 ← (Gen.projections.gridshift.sample_raw (α := α)) node sample ix y
            let x0 := t'1
            let t'2 ← (Gen.projections.gridshift.sample_raw (α := α)) node sample (ix + (1 : Int)) y
            let x1 := t'2
            let t'3 ← (Gen.projections.gridshift.sample_raw (α := α)) node sample (ix + (2 : Int)) y
            let x2 := t'3
            let t'4 ← (if 0 ≤ row ∧ row ≤ (2 ^ 64 - 1) then Except.ok row else Except.error ()).toOption
            let t'5 ← (if 0 ≤ row ∧ row ≤ (2 ^ 64 - 1) then Except.ok row else Except.error ()).toOption
            rows := Rs.setIdx rows t'5 ((Gen.projections.gridshift.quadratic (α := α)) fx x0 x1 x2)
          some ((Gen.projections.gridshift.quadratic (α := α)) fy (Rs.idx rows (0 : Int)) (Rs.idx rows (1 : Int)) (Rs.idx rows (2 : Int)))))
  let mut t'6 : α := default
  match plan.x with
  | some sample =>
    let t'8 ← take sample
    t'6 := t'8
  | none =>
    t'6 := (0.0 : α)
  let mut t'10 : α := default
  match plan.y with
  | some sample =>
    let t'12 ← take sample
    t'10 := t'12
  | none =>
    t'10 := (0.0 : α)
  let mut t'14 : α := default
  match plan.z with
  | some sample =>
    let t'16 ← take sample
    t'14 := t'16
  | none =>
    t'14 := (0.0 : α)
  let shift := ({ x := t'6, y := t'10, z := t'14 } : (Gen.projections.gridshift.Shift α))
  some ((Gen.projections.gridshift.finish_shift (α := α)) shift plan)

def Gen.projections.gridshift.g_interpolate {α : Type} [Num α] (set : (Gen.projections.gridshift.GridSet α)) (id' : Int) (xy : (α × α)) (plan : Gen.projections.gridshift.Plan) : (Option (Gen.projections.gridshift.Shift α)) := do
  let node := Rs.idx set.nodes id'
  let extent := node.extent
  let x := (xy.1 - extent.west) * extent.inv_x
  let y := (xy.2 - extent.south) * extent.inv_y
  let mut ix := (Gen.projections.gridshift.floor_i32 (α := α)) x
  let mut iy := (Gen.projections.gridshift.floor_i32 (α := α)) y
  let mut fx := x - (Num.ofInt ix : α)
  let mut fy := y - (Num.ofInt iy : α)
  let t'1 ← (Gen.projections.gridshift.snap_index (α := α)) ix fx node.width
  (ix, fx) := t'1
  let t'2 ← (Gen.projections.gridshift.snap_index (α := α)) iy fy node.height
  (iy, fy) := t'2
  if plan.bilinear = true then
    return (← some ((Gen.projections.gridshift.g_bilinear (α := α)) node ix iy fx fy plan))
  if ((fx ≤ (0.5 : α)) ∧ (ix > (0 : Int))) ∨ ((ix + (2 : Int)) = node.width) then
    ix := ix - (1 : Int)
    fx := fx + (1.0 : α)
  if ((fy ≤ (0.5 : α)) ∧ (iy > (0 : Int))) ∨ ((iy + (2 : Int)) = node.height) then
    iy := iy - (1 : Int)
    fy := fy + (1.0 : α)
  (Gen.projections.gridshift.g_biquad (α := α)) node ix iy fx fy plan

def Gen.projections.gridshift.h_corner {α : Type} [Num α] (node : (Gen.projections.gridshift.Node α)) (x : Int) (y : Int) : (Option (α × α)) := do
  let t'1 ← node.horizontal
  let spec := t'1
  let t'2 ← Gen.projections.gridshift.Node.value (α := α) node spec.lat x y
  let lat := t'2
  let t'3 ← Gen.projections.gridshift.Node.value (α := α) node spec.lon x y
  let lon := t'3
  let lat_r := (Gen.projections.gridshift.round_factor (α := α)) lat spec.to_radian
  let mut lon_r := (Gen.projections.gridshift.round_factor (α := α)) lon spec.to_radian
  if ¬ (spec.positive_east = true) then
    lon_r := -lon_r
  some (lon_r, lat_r)

def Gen.projections.gridshift.h_interpolate {α : Type} [Num α] (node : (Gen.projections.gridshift.Node α)) (east : α) (north : α) : (Option (α × α)) := do
  let x := east / node.extent.res_x
  let y := north / node.extent.res_y
  let mut ix := (Gen.projections.gridshift.floor_i32 (α := α)) x
  let mut iy := (Gen.projections.gridshift.floor_i32 (α := α)) y
  let mut fx := x - (Num.ofInt ix : α)
  let mut fy := y - (Num.ofInt iy : α)
  let t'1 ← (Gen.projections.gridshift.snap_index (α := α)) ix fx node.width
  (ix, fx) := t'1
  let t'2 ← (Gen.projections.gridshift.snap_index (α := α)) iy fy node.height
  (iy, fy) := t'2
  let t'3 ← (Gen.projections.gridshift.h_corner (α := α)) node ix iy
  let (lon00, lat00) := t'3
  let t'4 ← (Gen.projections.gridshift.h_corner (α := α)) node (ix + (1 : Int)) iy
  let (lon10, lat10) := t'4
  let t'5 ← (Gen.projections.gridshift.h_corner (α := α)) node ix (iy + (1 : Int))
  let (lon01, lat01) := t'5
  let t'6 ← (Gen.projections.gridshift.h_corner (α := α)) node (ix + (1 : Int)) (iy + (1 : Int))
  let (lon11, lat11) := t'6
  let mut west := (1.0 : α) - fx
  let mut east_w := fx
  let mut north_w := west
  let mut north_e := east_w
  north_e := north_e * fy
  north_w := north_w * fy
  let south := (1.0 : α) - fy
  west := west * south
  east_w := east_w * south
  some ((((west * lon00) + (east_w * lon10)) + (north_w * lon01)) + (north_e * lon11), (((west * lat00) + (east_w * lat10)) + (north_w * lat01)) + (north_e * lat11))

def Gen.projections.gridshift.plan_for {α : Type} [Num α] (set : (Gen.projections.gridshift.GridSet α)) (id' : Int) (kind : String) (interp : Gen.projections.gridshift.Interp) (height : Gen.projections.gridshift.Height) : (Option Gen.projections.gridshift.Plan) := Id.run do
  let node := Rs.idx set.nodes id'
  let projected := !node.extent.geographic
  let mut x : (Option Int) := none
  let mut y : (Option Int) := none
  let mut z : (Option Int) := none
  let mut easting := false
  for band in Rs.rangeI (0 : Int) node.spp do
    let desc := Gen.projections.gridshift.GridSet.meta_of (α := α) set id' ((if (-(2 ^ 31)) ≤ band ∧ band ≤ (2 ^ 31 - 1) then Except.ok band else Except.error ()).toOption.getD (0 : Int)) "DESCRIPTION"
    let unit := Gen.projections.gridshift.GridSet.meta_of (α := α) set id' ((if (-(2 ^ 31)) ≤ band ∧ band ≤ (2 ^ 31 - 1) then Except.ok band else Except.error ()).toOption.getD (0 : Int)) "UNITTYPE"
    if (¬ (projected = true)) ∧ (desc = "latitude_offset") then
      if (¬ (unit.isEmpty = true)) ∧ (unit ≠ "arc-second") then
        return none
      y := some band
    else
      if (¬ (projected = true)) ∧ (desc = "longitude_offset") then
        if (¬ (unit.isEmpty = true)) ∧ (unit ≠ "arc-second") then
          return none
        x := some band
      else
        if (projected = true) ∧ (desc = "easting_offset") then
          if (¬ (unit.isEmpty = true)) ∧ (unit ≠ "metre") then
            return none
          easting := true
          x := some band
        else
          if (projected = true) ∧ (desc = "northing_offset") then
            if (¬ (unit.isEmpty = true)) ∧ (unit ≠ "metre") then
              return none
            easting := true
            y := some band
          else
            if (match desc with | "ellipsoidal_height_offset" | "geoid_undulation" | "hydroid_height" | "vertical_offset" => true | _ => false) = true then
              if (¬ (unit.isEmpty = true)) ∧ (unit ≠ "metre") then
                return none
              z := some band
  if (((node.spp ≥ (2 : Int)) ∧ (y.isNone = true)) ∧ (x.isNone = true)) ∧ (kind = "HORIZONTAL_OFFSET") then
    if projected = true then
      easting := true
      x := some (0 : Int)
      y := some (1 : Int)
    else
      x := some (1 : Int)
      y := some (0 : Int)
  if ((kind = "HORIZONTAL_OFFSET") ∨ (kind = "GEOGRAPHIC_3D_OFFSET")) ∧ ((x.isNone = true) ∨ (y.isNone = true)) then
    return none
  if ((match kind with | "ELLIPSOIDAL_HEIGHT_OFFSET" | "VERTICAL_OFFSET_GEOGRAPHIC_TO_VERTICAL" | "VERTICAL_OFFSET_VERTICAL_TO_VERTICAL" | "GEOGRAPHIC_3D_OFFSET" => true | _ => false) = true) ∧ (z.isNone = true) then
    return none
  let mut t'1 : String := default
  match interp with
  | Gen.projections.gridshift.Interp.Bilinear =>
    t'1 := "bilinear"
  | Gen.projections.gridshift.Interp.Biquadratic =>
    t'1 := "biquadratic"
  | Gen.projections.gridshift.Interp.FromGrid =>
    let text := Gen.projections.gridshift.GridSet.meta_of (α := α) set id' (-1 : Int) "interpolation_method"
    if text.isEmpty = true then
      t'1 := "bilinear"
    else
      if (text = "bilinear") ∨ (text = "biquadratic") then
        if text = "bilinear" then
          t'1 := "bilinear"
        else
          t'1 := "biquadratic"
      else
        return none
  let method := t'1
  let bilinear := ((decide (method = "bilinear")) || (decide (node.width < (3 : Int)))) || (decide (node.height < (3 : Int)))
  if (match height with | Gen.projections.gridshift.Height.Skip => true | _ => false) = true then
    z := none
  return some ({ x := x, y := y, z := z, easting := easting, bilinear := bilinear } : Gen.projections.gridshift.Plan)

end ProjModel
