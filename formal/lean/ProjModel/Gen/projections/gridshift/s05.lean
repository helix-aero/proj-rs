-- Written by formal/extract from src/projections/gridshift/mod.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.ellipsoid
import ProjModel.Gen.engine.s00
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

@[nospecialize] def Gen.projections.gridshift.Generic.distance_ellipsoid {α : Type} [Num α] (self : (Gen.projections.gridshift.Generic α)) : (α × α) :=
  (self.a, self.es)

inductive Gen.projections.gridshift.Located (α : Type) where
  | Null
  | At (f0 : (Gen.projections.gridshift.GridSet α)) (f1 : Int)
deriving Inhabited

@[nospecialize] def Gen.projections.gridshift.GridSet.deepest.once {α : Type} [Num α] (rec' : ∀ (self : (Gen.projections.gridshift.GridSet α)) (id' : Int) (x : α) (y : α) (eps_mode : Gen.projections.gridshift.Eps), Int) (self : (Gen.projections.gridshift.GridSet α)) (id' : Int) (x : α) (y : α) (eps_mode : Gen.projections.gridshift.Eps) : Int := Id.run do
  for child in (Rs.idx self.nodes id').children do
    let eps := match eps_mode with | Gen.projections.gridshift.Eps.Horizontal => Gen.projections.gridshift.Extent.epsilon (α := α) (Rs.idx self.nodes child).extent | Gen.projections.gridshift.Eps.Strict => (0.0 : α)
    if ((Gen.projections.gridshift.point_in (α := α)) (Rs.idx self.nodes child).extent x y eps) = true then
      return rec' self child x y eps_mode
  return id'

@[nospecialize] def Gen.projections.gridshift.GridSet.deepest.deep {α : Type} [Num α] (n : Nat) : ∀ (self : (Gen.projections.gridshift.GridSet α)) (id' : Int) (x : α) (y : α) (eps_mode : Gen.projections.gridshift.Eps), Int :=
  match n with
  | 0 => fun self id' x y eps_mode => default
  | n + 1 => fun self id' x y eps_mode => Gen.projections.gridshift.GridSet.deepest.once (α := α) (Gen.projections.gridshift.GridSet.deepest.deep (α := α) n) self id' x y eps_mode

@[nospecialize] def Gen.projections.gridshift.GridSet.deepest {α : Type} [Num α] (self : (Gen.projections.gridshift.GridSet α)) (id' : Int) (x : α) (y : α) (eps_mode : Gen.projections.gridshift.Eps) : Int :=
  Gen.projections.gridshift.GridSet.deepest.once (α := α) (Gen.projections.gridshift.GridSet.deepest.deep (α := α) Rs.loopFuel) self id' x y eps_mode

@[nospecialize] def Gen.projections.gridshift.Node.own_meta {α : Type} [Num α] (self : (Gen.projections.gridshift.Node α)) (sample : Int) (key : String) : String :=
  (Rs.mapGet self.meta' (sample, key)).getD default

@[nospecialize] def Gen.projections.gridshift.GridSet.meta_of {α : Type} [Num α] (self : (Gen.projections.gridshift.GridSet α)) (id' : Int) (sample : Int) (key : String) : String := Id.run do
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

@[nospecialize] def Gen.projections.gridshift.GridSet.kind_of {α : Type} [Num α] (self : (Gen.projections.gridshift.GridSet α)) (id' : Int) : String :=
  Gen.projections.gridshift.GridSet.meta_of (α := α) self id' (-1 : Int) "TYPE"

@[nospecialize] def Gen.projections.gridshift.GridSet.locate_type {α : Type} [Num α] (self : (Gen.projections.gridshift.GridSet α)) (kind : String) (x : α) (y : α) : (Option Gen.projections.gridshift.Hit) := Id.run do
  if self.null = true then
    return some Gen.projections.gridshift.Hit.Null
  for root in self.roots do
    if (Gen.projections.gridshift.GridSet.kind_of (α := α) self root) ≠ kind then
      continue
    if ((Gen.projections.gridshift.point_in (α := α)) (Rs.idx self.nodes root).extent x y (0.0 : α)) = true then
      return some (Gen.projections.gridshift.Hit.Grid (Gen.projections.gridshift.GridSet.deepest (α := α) self root x y Gen.projections.gridshift.Eps.Strict))
  return none

@[nospecialize] def Gen.projections.gridshift.find_typed {α : Type} [Num α] (sets : (Array (Gen.projections.gridshift.GridSet α))) (kind : String) (x : α) (y : α) : (Option (Gen.projections.gridshift.Located α)) := Id.run do
  for set in sets do
    match Gen.projections.gridshift.GridSet.locate_type (α := α) set kind x y with
    | some hit =>
      return some (match hit with | Gen.projections.gridshift.Hit.Null => Gen.projections.gridshift.Located.Null | Gen.projections.gridshift.Hit.Grid id' => Gen.projections.gridshift.Located.At set id')
    | _ =>
      pure ()
  return none

@[nospecialize] def Gen.projections.gridshift.Node.nodata_value {α : Type} [Num α] (self : (Gen.projections.gridshift.Node α)) (value : α) : Bool :=
  ((Option.map (fun (nodata : α) => decide ((decide (Num.eq value nodata)) = true)) self.nodata).getD false) || (Num.isNan value)

@[nospecialize] def Gen.projections.gridshift.plan_for {α : Type} [Num α] (set : (Gen.projections.gridshift.GridSet α)) (id' : Int) (kind : String) (interp : Gen.projections.gridshift.Interp) (height : Gen.projections.gridshift.Height) : (Option Gen.projections.gridshift.Plan) := Id.run do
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

@[nospecialize] def Gen.projections.gridshift.same_set {α : Type} [Num α] (a : (Gen.projections.gridshift.GridSet α)) (b : (Gen.projections.gridshift.GridSet α)) : Bool := Id.run do
  if (Int.ofNat a.nodes.size) ≠ (Int.ofNat b.nodes.size) then
    return false
  for index in Rs.rangeI (0 : Int) (Int.ofNat a.nodes.size) do
    let (x, y) := ((Rs.idx a.nodes index).extent, (Rs.idx b.nodes index).extent)
    if (((¬ Num.eq x.west y.west) ∨ (¬ Num.eq x.south y.south)) ∨ (¬ Num.eq x.east y.east)) ∨ (¬ Num.eq x.north y.north) then
      return false
  return true

@[nospecialize] def Gen.projections.gridshift.load_names {α : Type} [Num α] (text : String) (open' : (String → (Except Gen.projections.gridshift.Fail (Gen.projections.gridshift.GridSet α)))) : (Except Gen.engine.CreateError (Array (Gen.projections.gridshift.GridSet α))) := do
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

@[nospecialize] def Gen.projections.gridshift.GridSets.load {α : Type} [Num α] (self : (Gen.projections.gridshift.GridSets α)) : (Except Gen.engine.TransformError (Array (Gen.projections.gridshift.GridSet α))) :=
  Except.mapError (fun (_ : Gen.engine.CreateError) => Gen.engine.TransformError.NetworkUnavailable) ((Gen.network.with_context (α := α)) self.network (fun (_ : Unit) => (Gen.projections.gridshift.load_names (α := α)) self.grids self.open') : (Except Gen.engine.CreateError (Array (Gen.projections.gridshift.GridSet α))))

@[nospecialize] def Gen.projections.gridshift.GridSets.current' {α : Type} [Num α] (self : (Gen.projections.gridshift.GridSets α)) : (Except Gen.engine.TransformError (Array (Gen.projections.gridshift.GridSet α))) := do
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

@[nospecialize] def Gen.projections.gridshift.GridSets.reload {α : Type} [Num α] (self : (Gen.projections.gridshift.GridSets α)) : (Except Gen.engine.TransformError Unit) := do
  let mut slot : (Option (Array (Gen.projections.gridshift.GridSet α))) := (.ok self.current : Except Unit _).toOption.getD default
  slot := none
  let t'1 ← Gen.projections.gridshift.GridSets.load (α := α) self
  let sets := t'1
  slot := some sets
  return ()

@[nospecialize] def Gen.projections.gridshift.with_reloads {α : Type} [Num α] {T' : Type} [Inhabited T'] (grids : (Gen.projections.gridshift.GridSets α)) (body : ((Array (Gen.projections.gridshift.GridSet α)) → (Except Gen.engine.TransformError T'))) : (Except Gen.engine.TransformError T') := do
  for _ in Rs.rangeI (0 : Int) (Gen.projections.gridshift.MAX_RELOADS (α := α) : Int) do
    let t'1 ← Gen.projections.gridshift.GridSets.current' (α := α) grids
    let sets := t'1
    let (answer, changed) := ((Gen.projections.gridshift.tiles.with_tiles_watch (α := α)) (fun (_ : Unit) => body sets) : ((Except Gen.engine.TransformError T') × Bool))
    if ¬ (changed = true) then
      return (← answer)
    let t'2 ← Gen.projections.gridshift.GridSets.reload (α := α) grids
  throw Gen.engine.TransformError.NetworkUnavailable

@[nospecialize] def Gen.projections.gridshift.Generic.input_kind {α : Type} [Num α] (self : (Gen.projections.gridshift.Generic α)) : Gen.engine.IoKind :=
  if self.model.space = Gen.projections.gridshift.Domain.Projected then Gen.engine.IoKind.Projected else Gen.engine.IoKind.Angular

@[nospecialize] def Gen.projections.gridshift.Generic.output_kind {α : Type} [Num α] (self : (Gen.projections.gridshift.Generic α)) : Gen.engine.IoKind :=
  Gen.projections.gridshift.Generic.input_kind (α := α) self

structure Gen.projections.gridshift.Horizontal (α : Type) where
  sets : (Gen.projections.gridshift.GridSets α)
  t_epoch : α
  t_final : α
  a : α
  es : α
  prepare : Gen.engine.Prepare
deriving Inhabited

@[nospecialize] def Gen.projections.gridshift.Horizontal.distance_ellipsoid {α : Type} [Num α] (self : (Gen.projections.gridshift.Horizontal α)) : (α × α) :=
  (self.a, self.es)

@[nospecialize] def Gen.projections.gridshift.GridSet.locate {α : Type} [Num α] (self : (Gen.projections.gridshift.GridSet α)) (x : α) (y : α) (eps_mode : Gen.projections.gridshift.Eps) : (Option Gen.projections.gridshift.Hit) := Id.run do
  if self.null = true then
    return some Gen.projections.gridshift.Hit.Null
  for root in self.roots do
    let eps := match eps_mode with | Gen.projections.gridshift.Eps.Horizontal => Gen.projections.gridshift.Extent.epsilon (α := α) (Rs.idx self.nodes root).extent | Gen.projections.gridshift.Eps.Strict => (0.0 : α)
    if ((Gen.projections.gridshift.point_in (α := α)) (Rs.idx self.nodes root).extent x y eps) = true then
      return some (Gen.projections.gridshift.Hit.Grid (Gen.projections.gridshift.GridSet.deepest (α := α) self root x y eps_mode))
  return none

@[nospecialize] def Gen.projections.gridshift.find_horizontal {α : Type} [Num α] (sets : (Array (Gen.projections.gridshift.GridSet α))) (x : α) (y : α) : (Option (Gen.projections.gridshift.Located α)) := Id.run do
  for set in sets do
    match Gen.projections.gridshift.GridSet.locate (α := α) set x y Gen.projections.gridshift.Eps.Horizontal with
    | some hit =>
      return some (match hit with | Gen.projections.gridshift.Hit.Null => Gen.projections.gridshift.Located.Null | Gen.projections.gridshift.Hit.Grid id' => Gen.projections.gridshift.Located.At set id')
    | _ =>
      pure ()
  return none

@[nospecialize] def Gen.projections.gridshift.Horizontal.input_kind {α : Type} [Num α] (self : (Gen.projections.gridshift.Horizontal α)) : Gen.engine.IoKind :=
  Gen.engine.IoKind.Angular

@[nospecialize] def Gen.projections.gridshift.Horizontal.output_kind {α : Type} [Num α] (self : (Gen.projections.gridshift.Horizontal α)) : Gen.engine.IoKind :=
  Gen.engine.IoKind.Angular

structure Gen.projections.gridshift.Vertical (α : Type) where
  sets : (Gen.projections.gridshift.GridSets α)
  multiplier : α
  t_epoch : α
  t_final : α
  a : α
  es : α
  prepare : Gen.engine.Prepare
deriving Inhabited

@[nospecialize] def Gen.projections.gridshift.Vertical.distance_ellipsoid {α : Type} [Num α] (self : (Gen.projections.gridshift.Vertical α)) : (α × α) :=
  (self.a, self.es)

@[nospecialize] def Gen.projections.gridshift.find_vertical {α : Type} [Num α] (sets : (Array (Gen.projections.gridshift.GridSet α))) (x : α) (y : α) : (Option (Gen.projections.gridshift.Located α)) := Id.run do
  for set in sets do
    match Gen.projections.gridshift.GridSet.locate (α := α) set x y Gen.projections.gridshift.Eps.Strict with
    | some hit =>
      return some (match hit with | Gen.projections.gridshift.Hit.Null => Gen.projections.gridshift.Located.Null | Gen.projections.gridshift.Hit.Grid id' => Gen.projections.gridshift.Located.At set id')
    | _ =>
      pure ()
  return none

@[nospecialize] def Gen.projections.gridshift.Vertical.input_kind {α : Type} [Num α] (self : (Gen.projections.gridshift.Vertical α)) : Gen.engine.IoKind :=
  Gen.engine.IoKind.Angular

@[nospecialize] def Gen.projections.gridshift.Vertical.output_kind {α : Type} [Num α] (self : (Gen.projections.gridshift.Vertical α)) : Gen.engine.IoKind :=
  Gen.engine.IoKind.Angular

structure Gen.projections.gridshift.XyzShift (α : Type) where
  sets : (Gen.projections.gridshift.GridSets α)
  grid_ref_is_input : Bool
  multiplier : α
  earth : (Gen.ellipsoid.Ellipsoid α)
  a : α
  es : α
deriving Inhabited

@[nospecialize] def Gen.projections.gridshift.XyzShift.distance_ellipsoid {α : Type} [Num α] (self : (Gen.projections.gridshift.XyzShift α)) : (α × α) :=
  (self.a, self.es)

@[nospecialize] def Gen.projections.gridshift.XyzShift.iteration {α : Type} [Num α] (self : (Gen.projections.gridshift.XyzShift α)) (way : Gen.projections.gridshift.Way) : Gen.projections.gridshift.XyzIteration :=
  (let iterate := match way with | Gen.projections.gridshift.Way.Forward => !self.grid_ref_is_input | Gen.projections.gridshift.Way.Inverse => self.grid_ref_is_input; if iterate = true then Gen.projections.gridshift.XyzIteration.Iterative else Gen.projections.gridshift.XyzIteration.Direct)

@[nospecialize] def Gen.projections.gridshift.translation_bands {α : Type} [Num α] (node : (Gen.projections.gridshift.Node α)) : (Int × Int × Int) := Id.run do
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

@[nospecialize] def Gen.projections.gridshift.XyzShift.input_kind {α : Type} [Num α] (self : (Gen.projections.gridshift.XyzShift α)) : Gen.engine.IoKind :=
  Gen.engine.IoKind.Cartesian

@[nospecialize] def Gen.projections.gridshift.XyzShift.output_kind {α : Type} [Num α] (self : (Gen.projections.gridshift.XyzShift α)) : Gen.engine.IoKind :=
  Gen.engine.IoKind.Cartesian

@[nospecialize] def Gen.projections.gridshift.GridSets.new {α : Type} [Num α] (grids : String) (open' : (String → (Except Gen.projections.gridshift.Fail (Gen.projections.gridshift.GridSet α)))) (sets : (Array (Gen.projections.gridshift.GridSet α))) : (Gen.projections.gridshift.GridSets α) :=
  ({ grids := grids, open' := open', network := Gen.network.context (α := α), current := some sets } : (Gen.projections.gridshift.GridSets α))

@[nospecialize] def Gen.projections.gridshift.classify {α : Type} [Num α] (sets : (Array (Gen.projections.gridshift.GridSet α))) : (Except Gen.engine.CreateError (Gen.projections.gridshift.Model α)) := do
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

@[nospecialize] def Gen.projections.gridshift.GridSet.release_files {α : Type} [Num α] (self : (Gen.projections.gridshift.GridSet α)) : Unit := Id.run do
  for node in self.nodes do
    match node.samples with
    | Gen.projections.gridshift.tiles.Samples.Lazy lazy =>
      pure ()
    | _ =>
      pure ()
  return ()

@[nospecialize] def Gen.projections.gridshift.load_all {α : Type} [Num α] (text : String) (open' : (String → (Except Gen.projections.gridshift.Fail (Gen.projections.gridshift.GridSet α)))) : (Except Gen.engine.CreateError (Array (Gen.projections.gridshift.GridSet α))) := do
  let t'1 ← (Gen.projections.gridshift.load_names (α := α)) text open'
  let sets := t'1
  if ¬ ((Gen.projections.gridshift.KEEP_OPEN (α := α) : Bool) = true) then
    for set in sets do
      pure ()
  return sets

@[nospecialize] def Gen.projections.gridshift.GridSet.fresh {α : Type} [Num α] : (Gen.projections.gridshift.GridSet α) :=
  ({ nodes := #[], roots := #[], first_root := none, null := false } : (Gen.projections.gridshift.GridSet α))

@[nospecialize] def Gen.projections.gridshift.GridSet.find_name {α : Type} [Num α] (self : (Gen.projections.gridshift.GridSet α)) (name : String) (skip : Int) : (Option Int) :=
  (self.nodes.mapIdx fun k x => ((k : Int), x)).findSome? (fun ((index, node) : (Int × (Gen.projections.gridshift.Node α))) => if ((decide (index ≠ skip)) && (decide (node.grid_name = name))) then some index else none)

@[nospecialize] def Gen.projections.gridshift.GridSet.local_type {α : Type} [Num α] (self : (Gen.projections.gridshift.GridSet α)) (id' : Int) : String :=
  Gen.projections.gridshift.Node.own_meta (α := α) (Rs.idx self.nodes id') (-1 : Int) "TYPE"

@[nospecialize] def Gen.projections.gridshift.GridSet.nest.once {α : Type} [Num α] (rec' : ∀ (self : (Gen.projections.gridshift.GridSet α)) (parent : Int) (id' : Int), (Gen.projections.gridshift.GridSet α)) (self : (Gen.projections.gridshift.GridSet α)) (parent : Int) (id' : Int) : (Gen.projections.gridshift.GridSet α) := Id.run do
  let mut self := self
  let extent := (Rs.idx self.nodes id').extent
  let host := (Rs.idx self.nodes parent).children.find? (fun (child : Int) => Gen.projections.gridshift.Extent.contains (α := α) (Rs.idx self.nodes child).extent extent)
  match host with
  | some child =>
    let t'3 := rec' self child id'
    self := t'3
  | _ =>
    self := ({ self with nodes := Rs.setIdx self.nodes parent ({ (Rs.idx self.nodes parent) with children := (Rs.idx self.nodes parent).children.push id' } : (Gen.projections.gridshift.Node α)) } : (Gen.projections.gridshift.GridSet α))
  return self

@[nospecialize] def Gen.projections.gridshift.GridSet.nest.deep {α : Type} [Num α] (n : Nat) : ∀ (self : (Gen.projections.gridshift.GridSet α)) (parent : Int) (id' : Int), (Gen.projections.gridshift.GridSet α) :=
  match n with
  | 0 => fun self parent id' => default
  | n + 1 => fun self parent id' => Gen.projections.gridshift.GridSet.nest.once (α := α) (Gen.projections.gridshift.GridSet.nest.deep (α := α) n) self parent id'

@[nospecialize] def Gen.projections.gridshift.GridSet.nest {α : Type} [Num α] (self : (Gen.projections.gridshift.GridSet α)) (parent : Int) (id' : Int) : (Gen.projections.gridshift.GridSet α) :=
  Gen.projections.gridshift.GridSet.nest.once (α := α) (Gen.projections.gridshift.GridSet.nest.deep (α := α) Rs.loopFuel) self parent id'

@[nospecialize] def Gen.projections.gridshift.GridSet.note_root {α : Type} [Num α] (self : (Gen.projections.gridshift.GridSet α)) (id' : Int) : (Gen.projections.gridshift.GridSet α) := Id.run do
  let mut self := self
  if self.first_root.isNone = true then
    self := ({ self with first_root := some id' } : (Gen.projections.gridshift.GridSet α))
  return self

@[nospecialize] def Gen.projections.gridshift.GridSet.insert {α : Type} [Num α] (self : (Gen.projections.gridshift.GridSet α)) (node : (Gen.projections.gridshift.Node α)) (attach : Gen.projections.gridshift.Attach) : (Gen.projections.gridshift.GridSet α) := Id.run do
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

@[nospecialize] def Gen.projections.gridshift.GridSet.null_grid {α : Type} [Num α] : (Gen.projections.gridshift.GridSet α) :=
  ({ nodes := #[], roots := #[], first_root := none, null := true } : (Gen.projections.gridshift.GridSet α))

@[nospecialize] def Gen.projections.gridshift.GridSet.from_ctable2 {α : Type} [Num α] (bytes : (Array Int)) : (Except Gen.projections.gridshift.Fail (Gen.projections.gridshift.GridSet α)) := do
  if ((Int.ofNat bytes.size) < (160 : Int)) ∨ (¬ (((Gen.projections.gridshift.is_ctable2 (α := α)) bytes) = true)) then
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
  let north := south + (res_y * ((Num.ofInt height : α) - (1.0 : α)))
  let t'12 ← Except.mapError (fun (() : Unit) => Gen.projections.gridshift.Fail.Invalid) ((Gen.projections.gridshift.Extent.try_new (α := α)) Gen.projections.gridshift.Domain.Geographic west south east north res_x res_y)
  let extent := t'12
  let mut set := Gen.projections.gridshift.GridSet.fresh (α := α)
  let t'14 := Gen.projections.gridshift.GridSet.insert (α := α) set ({ width := width, height := height, extent := extent, bottom_up := true, spp := (2 : Int), samples := Gen.projections.gridshift.tiles.Samples.Flat samples, scale := #[], offset := #[], nodata := none, meta' := #[], grid_name := "", parent_name := "", children := #[], inherit := none, horizontal := some ({ lat := (1 : Int), lon := (0 : Int), to_radian := (1.0 : α), positive_east := false } : (Gen.projections.gridshift.HorizSpec α)), vertical := none } : (Gen.projections.gridshift.Node α)) Gen.projections.gridshift.Attach.Extent
  set := t'14
  if set.roots.isEmpty = true then
    throw Gen.projections.gridshift.Fail.Invalid
  return set

@[nospecialize] def Gen.projections.gridshift.GridSet.from_ntv2 {α : Type} [Num α] (grids : (Array (Gen.projections.gridshift.ntv2.NtvGrid α))) : (Gen.projections.gridshift.GridSet α) := Id.run do
  let mut set := Gen.projections.gridshift.GridSet.fresh (α := α)
  for grid in grids do
    let spp := (2 : Int)
    let node := ({ width := grid.width, height := grid.height, extent := grid.extent, bottom_up := true, spp := spp, samples := Gen.projections.gridshift.tiles.Samples.Flat grid.samples, scale := #[], offset := #[], nodata := none, meta' := #[], grid_name := grid.grid_name, parent_name := grid.parent_name, children := #[], inherit := none, horizontal := some ({ lat := (0 : Int), lon := (1 : Int), to_radian := (1.0 : α), positive_east := true } : (Gen.projections.gridshift.HorizSpec α)), vertical := none } : (Gen.projections.gridshift.Node α))
    let t'2 := Gen.projections.gridshift.GridSet.insert (α := α) set node Gen.projections.gridshift.Attach.ParentName
    set := t'2
  return set

@[nospecialize] def Gen.projections.gridshift.GridSet.from_gtx {α : Type} [Num α] (bytes : (Array Int)) : (Except Gen.projections.gridshift.Fail (Gen.projections.gridshift.GridSet α)) := do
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

end ProjModel
