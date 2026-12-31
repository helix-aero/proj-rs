-- Written by formal/extract from src/projections/gridshift/mod.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.angle
import ProjModel.Gen.engine.s00
import ProjModel.Gen.engine.s01
import ProjModel.Gen.gridpath.s05
import ProjModel.Gen.projections.gridshift.geotiff.s05
import ProjModel.Gen.projections.gridshift.s00
import ProjModel.Gen.projections.gridshift.s01
import ProjModel.Gen.projections.gridshift.s05
import ProjModel.Gen.projections.gridshift.tiles.s05

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.projections.gridshift.Node.value {α : Type} [Num α] (self : (Gen.projections.gridshift.Node α)) (sample : Int) (x : Int) (y : Int) : (Option α) := do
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

@[nospecialize] def Gen.projections.gridshift.sample_raw {α : Type} [Num α] (node : (Gen.projections.gridshift.Node α)) (sample : Int) (x : Int) (y : Int) : (Option α) := do
  let t'1 ← Gen.projections.gridshift.Node.value (α := α) node sample x y
  let value := t'1
  if (Gen.projections.gridshift.Node.nodata_value (α := α) node value) = true then
    return (← none)
  some value

@[nospecialize] def Gen.projections.gridshift.remaining_corners {α : Type} [Num α] (node : (Gen.projections.gridshift.Node α)) (sample : Int) (p'2 : (Int × Int)) (p'3 : (α × α)) : (Option α) := Id.run do
  let (ix, iy) := p'2
  let (fx, fy) := p'3
  let corners := #[(ix, iy, ((1.0 : α) - fx) * ((1.0 : α) - fy)), (ix + (1 : Int), iy, fx * ((1.0 : α) - fy)), (ix, iy + (1 : Int), ((1.0 : α) - fx) * fy), (ix + (1 : Int), iy + (1 : Int), fx * fy)]
  let mut sum := (0.0 : α)
  let mut total := (0.0 : α)
  for (x, y, weight) in corners do
    match (Gen.projections.gridshift.sample_raw (α := α)) node sample x y with
    | some value =>
      sum := sum + (value * weight)
      total := total + weight
    | _ =>
      pure ()
  return if (decide (total > (0.0 : α))) then some (sum / total) else none

@[nospecialize] def Gen.projections.gridshift.g_interpolate {α : Type} [Num α] (set : (Gen.projections.gridshift.GridSet α)) (id' : Int) (xy : (α × α)) (plan : Gen.projections.gridshift.Plan) : (Option (Gen.projections.gridshift.Shift α)) := do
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
  match (plan.x.bind fun _ => plan.y, plan.z) with
  | (none, some sample) =>
    let complete := (Rs.rangeI iy ((iy + (1 : Int)) + 1)).all (fun (y'3 : Int) => (Rs.rangeI ix ((ix + (1 : Int)) + 1)).all (fun (x'4 : Int) => ((Gen.projections.gridshift.sample_raw (α := α)) node sample x'4 y'3).isSome))
    if ¬ (complete = true) then
      let t'5 ← (Gen.projections.gridshift.remaining_corners (α := α)) node sample (ix, iy) (fx, fy)
      let z := t'5
      return (← some ({ x := (0.0 : α), y := (0.0 : α), z := z } : (Gen.projections.gridshift.Shift α)))
  | _ =>
    pure ()
  if plan.bilinear = true then
    return (← ((Gen.projections.gridshift.g_shift (α := α)) plan (fun (sample : Int) => (do
            let t'6 ← (Gen.projections.gridshift.sample_raw (α := α)) node sample ix iy
            let v00 := t'6
            let t'7 ← (Gen.projections.gridshift.sample_raw (α := α)) node sample (ix + (1 : Int)) iy
            let v10 := t'7
            let t'8 ← (Gen.projections.gridshift.sample_raw (α := α)) node sample ix (iy + (1 : Int))
            let v01 := t'8
            let t'9 ← (Gen.projections.gridshift.sample_raw (α := α)) node sample (ix + (1 : Int)) (iy + (1 : Int))
            let v11 := t'9
            some ((Gen.projections.gridshift.bilinear (α := α)) fx fy v00 v10 v01 v11)))))
  if ((fx ≤ (0.5 : α)) ∧ (ix > (0 : Int))) ∨ ((ix + (2 : Int)) = node.width) then
    ix := ix - (1 : Int)
    fx := fx + (1.0 : α)
  if ((fy ≤ (0.5 : α)) ∧ (iy > (0 : Int))) ∨ ((iy + (2 : Int)) = node.height) then
    iy := iy - (1 : Int)
    fy := fy + (1.0 : α)
  ((Gen.projections.gridshift.g_shift (α := α)) plan (fun (sample : Int) => (do
          let mut rows := Array.replicate (Int.toNat (3 : Int)) (0.0 : α)
          for t'11 in Rs.rangeI 0 (Rs.imin (Int.ofNat rows.size) (Int.ofNat (Rs.rangeI iy (iy + (3 : Int))).size)) do
            let t'14 := t'11
            let y'15 := Rs.idx (Rs.rangeI iy (iy + (3 : Int))) t'11
            let t'16 ← (Gen.projections.gridshift.sample_raw (α := α)) node sample ix y'15
            let x0 := t'16
            let t'17 ← (Gen.projections.gridshift.sample_raw (α := α)) node sample (ix + (1 : Int)) y'15
            let x1 := t'17
            let t'18 ← (Gen.projections.gridshift.sample_raw (α := α)) node sample (ix + (2 : Int)) y'15
            let x2 := t'18
            rows := Rs.setIdx rows t'14 ((Gen.projections.gridshift.quadratic (α := α)) fx x0 x1 x2)
          some ((Gen.projections.gridshift.quadratic (α := α)) fy (Rs.idx rows (0 : Int)) (Rs.idx rows (1 : Int)) (Rs.idx rows (2 : Int))))))

@[nospecialize] def Gen.projections.gridshift.Generic.one {α : Type} [Num α] (self : (Gen.projections.gridshift.Generic α)) (sets : (Array (Gen.projections.gridshift.GridSet α))) (kind : String) (pass : Gen.projections.gridshift.Pass) (coord : (Gen.engine.Coord α)) (way : Gen.projections.gridshift.Way) (located : (Gen.projections.gridshift.Located α)) : (Except Gen.engine.TransformError (Gen.engine.Coord α)) := do
  let inverse := match way with | Gen.projections.gridshift.Way.Inverse => true | _ => false
  let vertical_only := match pass with | Gen.projections.gridshift.Pass.Vertical => true | _ => false
  let Gen.projections.gridshift.Located.At set id' := located
    | return coord
  let mut set := set
  let mut id' := id'
  let t'2 ← Rs.okOr ((Gen.projections.gridshift.plan_for (α := α)) set id' kind self.model.interpolation self.model.height) Gen.engine.TransformError.OutsideGrid
  let mut plan := t'2
  let mut extent := (Rs.idx set.nodes id').extent
  let (nx, ny) := (Gen.projections.gridshift.normalize_xy (α := α)) extent coord.x coord.y
  let mut nx := nx
  let mut ny := ny
  let some shift := (Gen.projections.gridshift.g_interpolate (α := α)) set id' (nx, ny) plan
    | throw Gen.engine.TransformError.OutsideGrid
  let mut shift := shift
  if (¬ ((Num.isFinite shift.x) = true)) ∨ (¬ ((Num.isFinite shift.y) = true)) then
    throw Gen.engine.TransformError.OutsideGrid
  if ¬ (inverse = true) then
    return ({ x := coord.x + shift.x, y := coord.y + shift.y, z := coord.z + shift.z, t := coord.t } : (Gen.engine.Coord α))
  if vertical_only = true then
    return ({ x := coord.x, y := coord.y, z := coord.z - shift.z, t := coord.t } : (Gen.engine.Coord α))
  let mut guess_x := nx - shift.x
  let mut guess_y := ny - shift.y
  if plan.bilinear = true then
    let mut left := (Gen.projections.gridshift.MAX_ITER (α := α) : Int)
    for _ in [0:Rs.loopFuel] do
      if ¬ (left > (0 : Int)) then break
      match (Gen.projections.gridshift.g_interpolate (α := α)) set id' (guess_x, guess_y) plan with
      | none =>
        shift := ({ shift with z := (0.0 : α) } : (Gen.projections.gridshift.Shift α))
        let some (Gen.projections.gridshift.Located.At next next_id) := (Gen.projections.gridshift.find_typed (α := α)) sets kind guess_x guess_y
          | break
        if (next_id = id') ∧ ((Rs.same set next) = true) then
          break
        let some next_plan := (Gen.projections.gridshift.plan_for (α := α)) next next_id kind self.model.interpolation self.model.height
          | break
        set := next
        id' := next_id
        plan := next_plan
        extent := (Rs.idx set.nodes id').extent
        (nx, ny) := (Gen.projections.gridshift.normalize_xy (α := α)) extent coord.x coord.y
        left := left - (1 : Int)
      | some next =>
        if ¬ ((Num.isFinite next.x) = true) then
          break
        let dif_x := (guess_x + next.x) - nx
        let dif_y := (guess_y + next.y) - ny
        shift := next
        guess_x := guess_x - dif_x
        guess_y := guess_y - dif_y
        left := left - (1 : Int)
        if ((dif_x * dif_x) + (dif_y * dif_y)) ≤ (Gen.projections.gridshift.TOL2 (α := α) : α) then
          break
    if left = (0 : Int) then
      throw Gen.engine.TransformError.OutsideGrid
  let x := if extent.geographic = true then ((Gen.angle.adjlon (α := α)) guess_x) else guess_x
  return ({ x := x, y := guess_y, z := coord.z - shift.z, t := coord.t } : (Gen.engine.Coord α))

@[nospecialize] def Gen.projections.gridshift.Generic.apply {α : Type} [Num α] (self : (Gen.projections.gridshift.Generic α)) (sets : (Array (Gen.projections.gridshift.GridSet α))) (coord : (Gen.engine.Coord α)) (way : Gen.projections.gridshift.Way) : (Except Gen.engine.TransformError (Gen.engine.Coord α)) := do
  let mut t'1 : (Gen.engine.Coord α) := default
  if self.model.space = Gen.projections.gridshift.Domain.Projected then
    if ((¬ ((Num.isFinite coord.x) = true)) ∨ (¬ ((Num.isFinite coord.y) = true))) ∨ (¬ ((Num.isFinite coord.z) = true)) then
      throw Gen.engine.TransformError.NonFinite
    t'1 := coord
  else
    let t'2 ← (Gen.projections.gridshift.enter (α := α)) Gen.engine.Prepare.Run way coord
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

@[nospecialize] def Gen.projections.gridshift.Generic.forward {α : Type} [Num α] (self : (Gen.projections.gridshift.Generic α)) (coord : (Gen.engine.Coord α)) : (Except Gen.engine.TransformError (Gen.engine.Coord α)) := do
  let t'1 ← ((Gen.projections.gridshift.with_reloads (α := α)) self.sets (fun (sets : (Array (Gen.projections.gridshift.GridSet α))) => Gen.projections.gridshift.Generic.apply (α := α) self sets coord Gen.projections.gridshift.Way.Forward) : (Except Gen.engine.TransformError (Gen.engine.Coord α)))
  let mut out := t'1
  out := ({ out with x := out.x + self.model.offset_x } : (Gen.engine.Coord α))
  out := ({ out with y := out.y + self.model.offset_y } : (Gen.engine.Coord α))
  return out

@[nospecialize] def Gen.projections.gridshift.Generic.inverse {α : Type} [Num α] (self : (Gen.projections.gridshift.Generic α)) (coord : (Gen.engine.Coord α)) : (Except Gen.engine.TransformError (Gen.engine.Coord α)) := do
  let mut coord := coord
  coord := ({ coord with x := coord.x - self.model.offset_x } : (Gen.engine.Coord α))
  coord := ({ coord with y := coord.y - self.model.offset_y } : (Gen.engine.Coord α))
  ((Gen.projections.gridshift.with_reloads (α := α)) self.sets (fun (sets : (Array (Gen.projections.gridshift.GridSet α))) => Gen.projections.gridshift.Generic.apply (α := α) self sets coord Gen.projections.gridshift.Way.Inverse) : (Except Gen.engine.TransformError (Gen.engine.Coord α)))

@[nospecialize] def Gen.projections.gridshift.Generic.toStep {α : Type} [Num α] (self : (Gen.projections.gridshift.Generic α)) : (Gen.engine.Step α) :=
  let base : (Gen.engine.Step α) := { (default : (Gen.engine.Step α)) with forward := Gen.projections.gridshift.Generic.forward (α := α) self, inverse := Gen.projections.gridshift.Generic.inverse (α := α) self, input_kind := Gen.projections.gridshift.Generic.input_kind (α := α) self, output_kind := Gen.projections.gridshift.Generic.output_kind (α := α) self, distance_ellipsoid := Gen.projections.gridshift.Generic.distance_ellipsoid (α := α) self }
  { base with angular_input_forward := Gen.engine.Step.angular_input_forward' (α := α) base, angular_output_forward := Gen.engine.Step.angular_output_forward' (α := α) base, degree_input_forward := Gen.engine.Step.degree_input_forward' (α := α) base, degree_output_forward := Gen.engine.Step.degree_output_forward' (α := α) base, pipeline_failure := Gen.engine.Step.pipeline_failure' (α := α) base, output_to_metre := Gen.engine.Step.output_to_metre' (α := α) base, unit_projection := Gen.engine.Step.unit_projection' (α := α) base, computes_height := Gen.engine.Step.computes_height' (α := α) base, needs_pipeline_stack := Gen.engine.Step.needs_pipeline_stack' (α := α) base, affine := Gen.engine.Step.affine' (α := α) base, stack_op := Gen.engine.Step.stack_op' (α := α) base, lower_gpu := Gen.engine.Step.lower_gpu' (α := α) base, forward_in_pipeline := Gen.engine.Step.forward_in_pipeline' (α := α) base, inverse_in_pipeline := Gen.engine.Step.inverse_in_pipeline' (α := α) base, forward_batch := Gen.engine.Step.forward_batch' (α := α) base, inverse_batch := Gen.engine.Step.inverse_batch' (α := α) base }

@[nospecialize] def Gen.projections.gridshift.h_corner {α : Type} [Num α] (node : (Gen.projections.gridshift.Node α)) (x : Int) (y : Int) : (Option (α × α)) := do
  let t'1 ← node.horizontal
  let spec := t'1
  let t'2 ← Gen.projections.gridshift.Node.value (α := α) node spec.lat x y
  let lat := t'2
  let t'3 ← Gen.projections.gridshift.Node.value (α := α) node spec.lon x y
  let lon := t'3
  if ((Gen.projections.gridshift.Node.nodata_value (α := α) node lat) = true) ∨ ((Gen.projections.gridshift.Node.nodata_value (α := α) node lon) = true) then
    return (← none)
  let lat_r := (Gen.projections.gridshift.round_factor (α := α)) lat spec.to_radian
  let mut lon_r := (Gen.projections.gridshift.round_factor (α := α)) lon spec.to_radian
  if ¬ (spec.positive_east = true) then
    lon_r := -lon_r
  some (lon_r, lat_r)

@[nospecialize] def Gen.projections.gridshift.h_interpolate {α : Type} [Num α] (node : (Gen.projections.gridshift.Node α)) (east : α) (north : α) : (Option (α × α)) := do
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

@[nospecialize] def Gen.projections.gridshift.Horizontal.apply {α : Type} [Num α] (self : (Gen.projections.gridshift.Horizontal α)) (sets : (Array (Gen.projections.gridshift.GridSet α))) (coord : (Gen.engine.Coord α)) (way : Gen.projections.gridshift.Way) : (Except Gen.engine.TransformError (Gen.engine.Coord α)) := do
  let inverse := match way with | Gen.projections.gridshift.Way.Inverse => true | _ => false
  if (¬ (sets.isEmpty = true)) ∧ ((sets.all (fun (set : (Gen.projections.gridshift.GridSet α)) => set.null)) = true) then
    return coord
  let t'1 ← (Gen.projections.gridshift.enter (α := α)) self.prepare way coord
  let coord'2 := t'1
  if sets.isEmpty = true then
    return coord'2
  let some located := (Gen.projections.gridshift.find_horizontal (α := α)) sets coord'2.x coord'2.y
    | throw Gen.engine.TransformError.OutsideGrid
  let Gen.projections.gridshift.Located.At set id' := located
    | return coord'2
  let mut set := set
  let mut id' := id'
  let (east, north) := (Gen.projections.gridshift.h_normalize (α := α)) (Rs.idx set.nodes id').extent coord'2.x coord'2.y
  let mut east := east
  let mut north := north
  let some (dlon, dlat) := (Gen.projections.gridshift.h_interpolate (α := α)) (Rs.idx set.nodes id') east north
    | throw Gen.engine.TransformError.OutsideGrid
  if ¬ (inverse = true) then
    return ({ x := coord'2.x + dlon, y := coord'2.y + dlat, z := coord'2.z, t := coord'2.t } : (Gen.engine.Coord α))
  let mut guess_e := east - dlon
  let mut guess_n := north - dlat
  let mut left := (Gen.projections.gridshift.MAX_ITER (α := α) : Int)
  for _ in [0:Rs.loopFuel] do
    if ¬ (left > (0 : Int)) then break
    match (Gen.projections.gridshift.h_interpolate (α := α)) (Rs.idx set.nodes id') guess_e guess_n with
    | none =>
      let lon := guess_e + (Rs.idx set.nodes id').extent.west
      let lat := guess_n + (Rs.idx set.nodes id').extent.south
      let some (Gen.projections.gridshift.Located.At next next_id) := (Gen.projections.gridshift.find_horizontal (α := α)) sets lon lat
        | break
      if (next_id = id') ∧ ((Rs.same next set) = true) then
        break
      set := next
      id' := next_id
      let extent := (Rs.idx set.nodes id').extent
      guess_e := lon - extent.west
      guess_n := lat - extent.south
      (east, north) := (Gen.projections.gridshift.h_normalize (α := α)) extent coord'2.x coord'2.y
      left := left - (1 : Int)
    | some (shift_e, shift_n) =>
      let dif_e := (guess_e + shift_e) - east
      let dif_n := (guess_n + shift_n) - north
      guess_e := guess_e - dif_e
      guess_n := guess_n - dif_n
      left := left - (1 : Int)
      if ((dif_e * dif_e) + (dif_n * dif_n)) ≤ (Gen.projections.gridshift.TOL2 (α := α) : α) then
        break
  if left = (0 : Int) then
    throw Gen.engine.TransformError.OutsideGrid
  let extent := (Rs.idx set.nodes id').extent
  return ({ x := (Gen.angle.adjlon (α := α)) (guess_e + extent.west), y := guess_n + extent.south, z := coord'2.z, t := coord'2.t } : (Gen.engine.Coord α))

@[nospecialize] def Gen.projections.gridshift.Horizontal.forward {α : Type} [Num α] (self : (Gen.projections.gridshift.Horizontal α)) (coord : (Gen.engine.Coord α)) : (Except Gen.engine.TransformError (Gen.engine.Coord α)) := do
  if ¬ (((Gen.projections.gridshift.in_window (α := α)) self.t_final self.t_epoch coord.t) = true) then
    return coord
  ((Gen.projections.gridshift.with_reloads (α := α)) self.sets (fun (sets : (Array (Gen.projections.gridshift.GridSet α))) => Gen.projections.gridshift.Horizontal.apply (α := α) self sets coord Gen.projections.gridshift.Way.Forward) : (Except Gen.engine.TransformError (Gen.engine.Coord α)))

@[nospecialize] def Gen.projections.gridshift.Horizontal.inverse {α : Type} [Num α] (self : (Gen.projections.gridshift.Horizontal α)) (coord : (Gen.engine.Coord α)) : (Except Gen.engine.TransformError (Gen.engine.Coord α)) := do
  if ¬ (((Gen.projections.gridshift.in_window (α := α)) self.t_final self.t_epoch coord.t) = true) then
    return coord
  ((Gen.projections.gridshift.with_reloads (α := α)) self.sets (fun (sets : (Array (Gen.projections.gridshift.GridSet α))) => Gen.projections.gridshift.Horizontal.apply (α := α) self sets coord Gen.projections.gridshift.Way.Inverse) : (Except Gen.engine.TransformError (Gen.engine.Coord α)))

@[nospecialize] def Gen.projections.gridshift.Horizontal.toStep {α : Type} [Num α] (self : (Gen.projections.gridshift.Horizontal α)) : (Gen.engine.Step α) :=
  let base : (Gen.engine.Step α) := { (default : (Gen.engine.Step α)) with forward := Gen.projections.gridshift.Horizontal.forward (α := α) self, inverse := Gen.projections.gridshift.Horizontal.inverse (α := α) self, input_kind := Gen.projections.gridshift.Horizontal.input_kind (α := α) self, output_kind := Gen.projections.gridshift.Horizontal.output_kind (α := α) self, distance_ellipsoid := Gen.projections.gridshift.Horizontal.distance_ellipsoid (α := α) self }
  { base with angular_input_forward := Gen.engine.Step.angular_input_forward' (α := α) base, angular_output_forward := Gen.engine.Step.angular_output_forward' (α := α) base, degree_input_forward := Gen.engine.Step.degree_input_forward' (α := α) base, degree_output_forward := Gen.engine.Step.degree_output_forward' (α := α) base, pipeline_failure := Gen.engine.Step.pipeline_failure' (α := α) base, output_to_metre := Gen.engine.Step.output_to_metre' (α := α) base, unit_projection := Gen.engine.Step.unit_projection' (α := α) base, computes_height := Gen.engine.Step.computes_height' (α := α) base, needs_pipeline_stack := Gen.engine.Step.needs_pipeline_stack' (α := α) base, affine := Gen.engine.Step.affine' (α := α) base, stack_op := Gen.engine.Step.stack_op' (α := α) base, lower_gpu := Gen.engine.Step.lower_gpu' (α := α) base, forward_in_pipeline := Gen.engine.Step.forward_in_pipeline' (α := α) base, inverse_in_pipeline := Gen.engine.Step.inverse_in_pipeline' (α := α) base, forward_batch := Gen.engine.Step.forward_batch' (α := α) base, inverse_batch := Gen.engine.Step.inverse_batch' (α := α) base }

@[nospecialize] def Gen.projections.gridshift.bilinear_sample {α : Type} [Num α] (node : (Gen.projections.gridshift.Node α)) (sample : Int) (lon : α) (lat : α) : (Except Gen.engine.TransformError α) := do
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

@[nospecialize] def Gen.projections.gridshift.v_sample {α : Type} [Num α] (node : (Gen.projections.gridshift.Node α)) (lon : α) (lat : α) : (Except Gen.engine.TransformError α) :=
  (Gen.projections.gridshift.bilinear_sample (α := α)) node (node.vertical.getD (0 : Int)) lon lat

@[nospecialize] def Gen.projections.gridshift.Vertical.shift {α : Type} [Num α] (self : (Gen.projections.gridshift.Vertical α)) (sets : (Array (Gen.projections.gridshift.GridSet α))) (coord : (Gen.engine.Coord α)) (way : Gen.projections.gridshift.Way) : (Except Gen.engine.TransformError (Gen.engine.Coord α)) := do
  let inverse := match way with | Gen.projections.gridshift.Way.Inverse => true | _ => false
  if ¬ (((Gen.projections.gridshift.in_window (α := α)) self.t_final self.t_epoch coord.t) = true) then
    return coord
  let t'1 ← (Gen.projections.gridshift.enter (α := α)) self.prepare way coord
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

@[nospecialize] def Gen.projections.gridshift.Vertical.transform {α : Type} [Num α] (self : (Gen.projections.gridshift.Vertical α)) (coord : (Gen.engine.Coord α)) (way : Gen.projections.gridshift.Way) : (Except Gen.engine.TransformError (Gen.engine.Coord α)) :=
  ((Gen.projections.gridshift.with_reloads (α := α)) self.sets (fun (sets : (Array (Gen.projections.gridshift.GridSet α))) => Gen.projections.gridshift.Vertical.shift (α := α) self sets coord way) : (Except Gen.engine.TransformError (Gen.engine.Coord α)))

@[nospecialize] def Gen.projections.gridshift.Vertical.forward {α : Type} [Num α] (self : (Gen.projections.gridshift.Vertical α)) (coord : (Gen.engine.Coord α)) : (Except Gen.engine.TransformError (Gen.engine.Coord α)) :=
  Gen.projections.gridshift.Vertical.transform (α := α) self coord Gen.projections.gridshift.Way.Forward

@[nospecialize] def Gen.projections.gridshift.Vertical.inverse {α : Type} [Num α] (self : (Gen.projections.gridshift.Vertical α)) (coord : (Gen.engine.Coord α)) : (Except Gen.engine.TransformError (Gen.engine.Coord α)) :=
  Gen.projections.gridshift.Vertical.transform (α := α) self coord Gen.projections.gridshift.Way.Inverse

@[nospecialize] def Gen.projections.gridshift.Vertical.toStep {α : Type} [Num α] (self : (Gen.projections.gridshift.Vertical α)) : (Gen.engine.Step α) :=
  let base : (Gen.engine.Step α) := { (default : (Gen.engine.Step α)) with forward := Gen.projections.gridshift.Vertical.forward (α := α) self, inverse := Gen.projections.gridshift.Vertical.inverse (α := α) self, input_kind := Gen.projections.gridshift.Vertical.input_kind (α := α) self, output_kind := Gen.projections.gridshift.Vertical.output_kind (α := α) self, distance_ellipsoid := Gen.projections.gridshift.Vertical.distance_ellipsoid (α := α) self }
  { base with angular_input_forward := Gen.engine.Step.angular_input_forward' (α := α) base, angular_output_forward := Gen.engine.Step.angular_output_forward' (α := α) base, degree_input_forward := Gen.engine.Step.degree_input_forward' (α := α) base, degree_output_forward := Gen.engine.Step.degree_output_forward' (α := α) base, pipeline_failure := Gen.engine.Step.pipeline_failure' (α := α) base, output_to_metre := Gen.engine.Step.output_to_metre' (α := α) base, unit_projection := Gen.engine.Step.unit_projection' (α := α) base, computes_height := Gen.engine.Step.computes_height' (α := α) base, needs_pipeline_stack := Gen.engine.Step.needs_pipeline_stack' (α := α) base, affine := Gen.engine.Step.affine' (α := α) base, stack_op := Gen.engine.Step.stack_op' (α := α) base, lower_gpu := Gen.engine.Step.lower_gpu' (α := α) base, forward_in_pipeline := Gen.engine.Step.forward_in_pipeline' (α := α) base, inverse_in_pipeline := Gen.engine.Step.inverse_in_pipeline' (α := α) base, forward_batch := Gen.engine.Step.forward_batch' (α := α) base, inverse_batch := Gen.engine.Step.inverse_batch' (α := α) base }

@[nospecialize] def Gen.projections.gridshift.grid_delta {α : Type} [Num α] (shift : (Gen.projections.gridshift.XyzShift α)) (sets : (Array (Gen.projections.gridshift.GridSet α))) (lam : α) (phi : α) : (Except Gen.engine.TransformError (α × α × α)) := do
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

@[nospecialize] def Gen.projections.gridshift.direct_xyz {α : Type} [Num α] (shift : (Gen.projections.gridshift.XyzShift α)) (sets : (Array (Gen.projections.gridshift.GridSet α))) (coord : (Gen.engine.Coord α)) (factor : α) : (Except Gen.engine.TransformError (Gen.engine.Coord α)) := do
  let mut coord := coord
  let (lam, phi, _) := (Gen.engine.cartesian_to_geodetic (α := α)) shift.earth coord.x coord.y coord.z
  let t'1 ← (Gen.projections.gridshift.grid_delta (α := α)) shift sets lam phi
  let (dx, dy, dz) := t'1
  coord := ({ coord with x := coord.x + (factor * dx) } : (Gen.engine.Coord α))
  coord := ({ coord with y := coord.y + (factor * dy) } : (Gen.engine.Coord α))
  coord := ({ coord with z := coord.z + (factor * dz) } : (Gen.engine.Coord α))
  return coord

@[nospecialize] def Gen.projections.gridshift.iterative_xyz {α : Type} [Num α] (shift : (Gen.projections.gridshift.XyzShift α)) (sets : (Array (Gen.projections.gridshift.GridSet α))) (input : (Gen.engine.Coord α)) (factor : α) : (Except Gen.engine.TransformError (Gen.engine.Coord α)) := do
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

@[nospecialize] def Gen.projections.gridshift.XyzShift.transform {α : Type} [Num α] (self : (Gen.projections.gridshift.XyzShift α)) (coord : (Gen.engine.Coord α)) (factor : α) (how : Gen.projections.gridshift.XyzIteration) : (Except Gen.engine.TransformError (Gen.engine.Coord α)) :=
  ((Gen.projections.gridshift.with_reloads (α := α)) self.sets (fun (sets : (Array (Gen.projections.gridshift.GridSet α))) => match how with | Gen.projections.gridshift.XyzIteration.Iterative => (Gen.projections.gridshift.iterative_xyz (α := α)) self sets coord factor | Gen.projections.gridshift.XyzIteration.Direct => (Gen.projections.gridshift.direct_xyz (α := α)) self sets coord factor) : (Except Gen.engine.TransformError (Gen.engine.Coord α)))

@[nospecialize] def Gen.projections.gridshift.XyzShift.forward {α : Type} [Num α] (self : (Gen.projections.gridshift.XyzShift α)) (coord : (Gen.engine.Coord α)) : (Except Gen.engine.TransformError (Gen.engine.Coord α)) :=
  Gen.projections.gridshift.XyzShift.transform (α := α) self coord (1.0 : α) (Gen.projections.gridshift.XyzShift.iteration (α := α) self Gen.projections.gridshift.Way.Forward)

@[nospecialize] def Gen.projections.gridshift.XyzShift.inverse {α : Type} [Num α] (self : (Gen.projections.gridshift.XyzShift α)) (coord : (Gen.engine.Coord α)) : (Except Gen.engine.TransformError (Gen.engine.Coord α)) :=
  Gen.projections.gridshift.XyzShift.transform (α := α) self coord (-1.0 : α) (Gen.projections.gridshift.XyzShift.iteration (α := α) self Gen.projections.gridshift.Way.Inverse)

@[nospecialize] def Gen.projections.gridshift.XyzShift.toStep {α : Type} [Num α] (self : (Gen.projections.gridshift.XyzShift α)) : (Gen.engine.Step α) :=
  let base : (Gen.engine.Step α) := { (default : (Gen.engine.Step α)) with forward := Gen.projections.gridshift.XyzShift.forward (α := α) self, inverse := Gen.projections.gridshift.XyzShift.inverse (α := α) self, input_kind := Gen.projections.gridshift.XyzShift.input_kind (α := α) self, output_kind := Gen.projections.gridshift.XyzShift.output_kind (α := α) self, distance_ellipsoid := Gen.projections.gridshift.XyzShift.distance_ellipsoid (α := α) self }
  { base with angular_input_forward := Gen.engine.Step.angular_input_forward' (α := α) base, angular_output_forward := Gen.engine.Step.angular_output_forward' (α := α) base, degree_input_forward := Gen.engine.Step.degree_input_forward' (α := α) base, degree_output_forward := Gen.engine.Step.degree_output_forward' (α := α) base, pipeline_failure := Gen.engine.Step.pipeline_failure' (α := α) base, output_to_metre := Gen.engine.Step.output_to_metre' (α := α) base, unit_projection := Gen.engine.Step.unit_projection' (α := α) base, computes_height := Gen.engine.Step.computes_height' (α := α) base, needs_pipeline_stack := Gen.engine.Step.needs_pipeline_stack' (α := α) base, affine := Gen.engine.Step.affine' (α := α) base, stack_op := Gen.engine.Step.stack_op' (α := α) base, lower_gpu := Gen.engine.Step.lower_gpu' (α := α) base, forward_in_pipeline := Gen.engine.Step.forward_in_pipeline' (α := α) base, inverse_in_pipeline := Gen.engine.Step.inverse_in_pipeline' (α := α) base, forward_batch := Gen.engine.Step.forward_batch' (α := α) base, inverse_batch := Gen.engine.Step.inverse_batch' (α := α) base }

@[nospecialize] def Gen.projections.gridshift.node_from_ifd {α : Type} [Num α] (ifd : (Gen.projections.gridshift.geotiff.RawIfd α)) (horizontal : (Option (Gen.projections.gridshift.HorizSpec α))) (vertical : (Option Int)) : (Gen.projections.gridshift.Node α) :=
  (let grid_name := (Gen.projections.gridshift.lookup (α := α)) ifd.meta' (-1 : Int) "grid_name"; let parent_name := (Gen.projections.gridshift.lookup (α := α)) ifd.meta' (-1 : Int) "parent_grid_name"; ({ width := ifd.width, height := ifd.height, extent := ifd.extent, bottom_up := ifd.bottom_up, spp := ifd.spp, samples := ifd.samples, scale := ifd.scale, offset := ifd.offset, nodata := ifd.nodata, meta' := ifd.meta', grid_name := grid_name, parent_name := parent_name, children := #[], inherit := none, horizontal := horizontal, vertical := vertical } : (Gen.projections.gridshift.Node α)))

@[nospecialize] def Gen.projections.gridshift.GridSet.from_tiff_generic {α : Type} [Num α] (ifds : (Array (Gen.projections.gridshift.geotiff.RawIfd α))) : (Except Gen.projections.gridshift.Fail (Gen.projections.gridshift.GridSet α)) := do
  let mut set := Gen.projections.gridshift.GridSet.fresh (α := α)
  for (index, ifd) in ifds.mapIdx fun k x => ((k : Int), x) do
    let t'1 ← (Gen.projections.gridshift.skipped_page (α := α)) ifd.subfile index
    if t'1 = true then
      continue
    let t'3 := Gen.projections.gridshift.GridSet.insert (α := α) set ((Gen.projections.gridshift.node_from_ifd (α := α)) ifd none none) Gen.projections.gridshift.Attach.Extent
    set := t'3
  if set.roots.isEmpty = true then
    throw Gen.projections.gridshift.Fail.Invalid
  return set

inductive Gen.projections.gridshift.Source (α : Type) where
  | Bytes (f0 : (Array Int))
  | Tiles (f0 : (Array (Gen.projections.gridshift.geotiff.RawIfd α)))
deriving Inhabited

@[nospecialize] def Gen.projections.gridshift.GridSet.from_tiff_horizontal {α : Type} [Num α] (ifds : (Array (Gen.projections.gridshift.geotiff.RawIfd α))) : (Except Gen.projections.gridshift.Fail (Gen.projections.gridshift.GridSet α)) := do
  let mut set := Gen.projections.gridshift.GridSet.fresh (α := α)
  let mut lat_i := (0 : Int)
  let mut lon_i := (1 : Int)
  let mut factor := (Gen.projections.gridshift.ARCSEC (α := α) : α)
  let mut positive_east := true
  for (index, ifd) in ifds.mapIdx fun k x => ((k : Int), x) do
    let t'1 ← (Gen.projections.gridshift.skipped_page (α := α)) ifd.subfile index
    if t'1 = true then
      continue
    if ifd.spp < (2 : Int) then
      if index = (0 : Int) then
        throw Gen.projections.gridshift.Fail.Invalid
      continue
    let mut saw := false
    let mut saw_lat := false
    let mut saw_lon := false
    for band in Rs.rangeI (0 : Int) ifd.spp do
      let desc := (Gen.projections.gridshift.lookup (α := α)) ifd.meta' ((if (-(2 ^ 31)) ≤ band ∧ band ≤ (2 ^ 31 - 1) then Except.ok band else Except.error ()).toOption.getD (0 : Int)) "DESCRIPTION"
      if ¬ (desc.isEmpty = true) then
        saw := true
      if desc = "latitude_offset" then
        lat_i := band
        saw_lat := true
      else
        if desc = "longitude_offset" then
          lon_i := band
          saw_lon := true
    if ((saw = true) ∧ (¬ (saw_lat = true))) ∧ (¬ (saw_lon = true)) then
      if index = (0 : Int) then
        throw Gen.projections.gridshift.Fail.Invalid
      continue
    if ((saw_lat ≠ saw_lon) ∨ (lat_i ≥ ifd.spp)) ∨ (lon_i ≥ ifd.spp) then
      throw Gen.projections.gridshift.Fail.Invalid
    if saw_lon = true then
      let positive := (Gen.projections.gridshift.lookup (α := α)) ifd.meta' ((if (-(2 ^ 31)) ≤ lon_i ∧ lon_i ≤ (2 ^ 31 - 1) then Except.ok lon_i else Except.error ()).toOption.getD (0 : Int)) "positive_value"
      if ¬ (positive.isEmpty = true) then
        let mut t'2 : Bool := default
        match positive with
        | "east" =>
          t'2 := true
        | "west" =>
          t'2 := false
        | _ =>
          throw Gen.projections.gridshift.Fail.Invalid
        positive_east := t'2
    let unit_lat := (Gen.projections.gridshift.lookup (α := α)) ifd.meta' ((if (-(2 ^ 31)) ≤ lat_i ∧ lat_i ≤ (2 ^ 31 - 1) then Except.ok lat_i else Except.error ()).toOption.getD (0 : Int)) "UNITTYPE"
    let unit_lon := (Gen.projections.gridshift.lookup (α := α)) ifd.meta' ((if (-(2 ^ 31)) ≤ lon_i ∧ lon_i ≤ (2 ^ 31 - 1) then Except.ok lon_i else Except.error ()).toOption.getD (0 : Int)) "UNITTYPE"
    if unit_lat ≠ unit_lon then
      throw Gen.projections.gridshift.Fail.Invalid
    if ¬ (unit_lat.isEmpty = true) then
      let mut t'6 : α := default
      match unit_lat with
      | "arc-second" | "arc-seconds per year" =>
        t'6 := (Gen.projections.gridshift.ARCSEC (α := α) : α)
      | "radian" =>
        t'6 := (1.0 : α)
      | "degree" =>
        t'6 := (Num.pi : α) / (180.0 : α)
      | _ =>
        throw Gen.projections.gridshift.Fail.Invalid
      factor := t'6
    let spec := ({ lat := lat_i, lon := lon_i, to_radian := factor, positive_east := positive_east } : (Gen.projections.gridshift.HorizSpec α))
    let t'12 := Gen.projections.gridshift.GridSet.insert (α := α) set ((Gen.projections.gridshift.node_from_ifd (α := α)) ifd (some spec) none) Gen.projections.gridshift.Attach.Extent
    set := t'12
  if set.roots.isEmpty = true then
    throw Gen.projections.gridshift.Fail.Invalid
  return set

@[nospecialize] def Gen.projections.gridshift.GridSet.from_tiff_vertical {α : Type} [Num α] (ifds : (Array (Gen.projections.gridshift.geotiff.RawIfd α))) : (Except Gen.projections.gridshift.Fail (Gen.projections.gridshift.GridSet α)) := do
  let mut set := Gen.projections.gridshift.GridSet.fresh (α := α)
  let mut sample := (0 : Int)
  for (index, ifd) in ifds.mapIdx fun k x => ((k : Int), x) do
    let t'1 ← (Gen.projections.gridshift.skipped_page (α := α)) ifd.subfile index
    if t'1 = true then
      continue
    let mut saw := false
    let mut saw_shift := false
    for band in Rs.rangeI (0 : Int) ifd.spp do
      let desc := (Gen.projections.gridshift.lookup (α := α)) ifd.meta' ((if (-(2 ^ 31)) ≤ band ∧ band ≤ (2 ^ 31 - 1) then Except.ok band else Except.error ()).toOption.getD (0 : Int)) "DESCRIPTION"
      if ¬ (desc.isEmpty = true) then
        saw := true
      if (match desc with | "geoid_undulation" | "vertical_offset" | "hydroid_height" | "ellipsoidal_height_offset" => true | _ => false) = true then
        sample := band
        saw_shift := true
    if (saw = true) ∧ (¬ (saw_shift = true)) then
      if index = (0 : Int) then
        throw Gen.projections.gridshift.Fail.Invalid
      continue
    if sample ≥ ifd.spp then
      throw Gen.projections.gridshift.Fail.Invalid
    let t'3 := Gen.projections.gridshift.GridSet.insert (α := α) set ((Gen.projections.gridshift.node_from_ifd (α := α)) ifd none (some sample)) Gen.projections.gridshift.Attach.Extent
    set := t'3
  if set.roots.isEmpty = true then
    throw Gen.projections.gridshift.Fail.Invalid
  return set

@[nospecialize] def Gen.projections.gridshift.opened_name {α : Type} [Num α] (name : String) : String :=
  (Option.map (fun (path : String) => path) ((Gen.gridpath.resolve (α := α)) name)).getD ((fun (_ : Unit) => name) ())

end ProjModel
