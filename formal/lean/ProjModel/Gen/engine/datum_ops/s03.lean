-- Written by formal/extract from src/projections/datum_ops.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.engine.datum_ops.helmert_batch.s02
import ProjModel.Gen.engine.datum_ops.s00
import ProjModel.Gen.engine.datum_ops.s01
import ProjModel.Gen.engine.datum_ops.s02
import ProjModel.Gen.engine.s00
import ProjModel.Gen.engine.s01
import ProjModel.Gen.projections.webmerc_batch.s02

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.engine.datum_ops.EpochShift.new {α : Type} [Num α] (frame : (Gen.engine.Frame α)) (translation : (Array α)) (rate : (Array α)) (t_epoch : α) (law : (Gen.engine.datum_ops.Law α)) : (Gen.engine.datum_ops.EpochShift α) := Id.run do
  let mut shift := ({ frame := frame, tx := Rs.idx translation (0 : Int), ty := Rs.idx translation (1 : Int), tz := Rs.idx translation (2 : Int), dtx := Rs.idx rate (0 : Int), dty := Rs.idx rate (1 : Int), dtz := Rs.idx rate (2 : Int), t_epoch := t_epoch, law := law, fixed := none } : (Gen.engine.datum_ops.EpochShift α))
  shift := ({ shift with fixed := (Gen.engine.datum_ops.helmert_batch.Fixed.new (α := α)) shift } : (Gen.engine.datum_ops.EpochShift α))
  return shift

@[nospecialize] def Gen.engine.datum_ops.helmert {α : Type} [Num α] (params : Gen.engine.Params) (frame : (Gen.engine.Frame α)) : (Except Gen.engine.CreateError (Gen.engine.Step α)) := do
  let t'1 ← (Gen.engine.datum_ops.switch (α := α)) params "transpose"
  if (match t'1 with | some Gen.engine.datum_ops.Switch.On => true | _ => false) = true then
    throw ((Gen.engine.CreateError.illegal (α := α)) "helmert: 'transpose' argument is no longer valid. Use convention=position_vector/coordinate_frame")
  let t'2 ← (Gen.engine.datum_ops.optional_number (α := α)) params "x"
  let mut tx := t'2
  let t'3 ← (Gen.engine.datum_ops.optional_number (α := α)) params "y"
  let mut ty := t'3
  let t'4 ← (Gen.engine.datum_ops.optional_number (α := α)) params "z"
  let mut tz := t'4
  let t'5 ← (Gen.engine.datum_ops.optional_number (α := α)) params "rx"
  let mut rx_arc := t'5
  let t'6 ← (Gen.engine.datum_ops.optional_number (α := α)) params "ry"
  let mut ry_arc := t'6
  let t'7 ← (Gen.engine.datum_ops.optional_number (α := α)) params "rz"
  let mut rz_arc := t'7
  let mut scale := (0.0 : α)
  if (Gen.engine.Params.flag (α := α) params "towgs84") = true then
    let mut t'8 : (Array α) := default
    if (Gen.engine.Params.flag (α := α) params "nadgrids") = true then
      t'8 := Array.replicate (Int.toNat (7 : Int)) (0.0 : α)
    else
      let t'9 ← (Gen.engine.datum_ops.towgs84_values (α := α)) ((Gen.engine.Params.text (α := α) params "towgs84").getD "")
      t'8 := t'9
    let packed := t'8
    tx := Rs.idx packed (0 : Int)
    ty := Rs.idx packed (1 : Int)
    tz := Rs.idx packed (2 : Int)
    rx_arc := Rs.idx packed (3 : Int)
    ry_arc := Rs.idx packed (4 : Int)
    rz_arc := Rs.idx packed (5 : Int)
    scale := Rs.idx packed (6 : Int)
  let planar := Gen.engine.Params.flag (α := α) params "theta"
  if planar = true then
    scale := (1.0 : α)
  if (Gen.engine.Params.flag (α := α) params "s") = true then
    let t'10 ← (Gen.engine.datum_ops.optional_number (α := α)) params "s"
    scale := t'10
  if scale ≤ (-1.0e6 : α) then
    throw (Gen.engine.CreateError.IllegalValue "s")
  if (planar = true) ∧ (Num.eq scale (0.0 : α)) then
    throw (Gen.engine.CreateError.IllegalValue "s")
  let t'11 ← (Gen.engine.datum_ops.optional_number (α := α)) params "dx"
  let dtx := t'11
  let t'12 ← (Gen.engine.datum_ops.optional_number (α := α)) params "dy"
  let dty := t'12
  let t'13 ← (Gen.engine.datum_ops.optional_number (α := α)) params "dz"
  let dtz := t'13
  let t'14 ← (Gen.engine.datum_ops.optional_number (α := α)) params "drx"
  let drx_arc := t'14
  let t'15 ← (Gen.engine.datum_ops.optional_number (α := α)) params "dry"
  let dry_arc := t'15
  let t'16 ← (Gen.engine.datum_ops.optional_number (α := α)) params "drz"
  let drz_arc := t'16
  let t'17 ← (Gen.engine.datum_ops.optional_number (α := α)) params "ds"
  let ds := t'17
  let t'18 ← (Gen.engine.datum_ops.optional_number (α := α)) params "dtheta"
  let dtheta_arc := t'18
  let t'19 ← (Gen.engine.datum_ops.optional_number (α := α)) params "t_epoch"
  let t_epoch := t'19
  let mut t'20 : α := default
  if planar = true then
    let t'21 ← (Gen.engine.datum_ops.optional_number (α := α)) params "theta"
    t'20 := t'21
  else
    t'20 := (0.0 : α)
  let theta_arc := t'20
  let spin := (((((decide (¬ Num.eq rx_arc (0.0 : α))) || (decide (¬ Num.eq ry_arc (0.0 : α)))) || (decide (¬ Num.eq rz_arc (0.0 : α)))) || (decide (¬ Num.eq drx_arc (0.0 : α)))) || (decide (¬ Num.eq dry_arc (0.0 : α)))) || (decide (¬ Num.eq drz_arc (0.0 : α)))
  let mut t'22 : Gen.engine.datum_ops.Convention := default
  if spin = true then
    let t'23 ← (Gen.engine.datum_ops.convention_of (α := α)) params true
    t'22 := t'23
  else
    t'22 := Gen.engine.datum_ops.Convention.PositionVector
  let convention := t'22
  let mut t'24 : Gen.engine.datum_ops.AngleLaw := default
  let t'25 ← (Gen.engine.datum_ops.switch (α := α)) params "exact"
  match t'25 with
  | some Gen.engine.datum_ops.Switch.On =>
    t'24 := Gen.engine.datum_ops.AngleLaw.Exact
  | _ =>
    t'24 := Gen.engine.datum_ops.AngleLaw.Linear
  let angles := t'24
  let law := if planar = true then (Gen.engine.datum_ops.Law.Planar scale ds (theta_arc * (Gen.engine.datum_ops.ARCSEC_TO_RAD (α := α) : α)) (dtheta_arc * (Gen.engine.datum_ops.ARCSEC_TO_RAD (α := α) : α))) else (Gen.engine.datum_ops.Law.Spatial angles convention scale ds (rx_arc * (Gen.engine.datum_ops.ARCSEC_TO_RAD (α := α) : α)) (ry_arc * (Gen.engine.datum_ops.ARCSEC_TO_RAD (α := α) : α)) (rz_arc * (Gen.engine.datum_ops.ARCSEC_TO_RAD (α := α) : α)) (drx_arc * (Gen.engine.datum_ops.ARCSEC_TO_RAD (α := α) : α)) (dry_arc * (Gen.engine.datum_ops.ARCSEC_TO_RAD (α := α) : α)) (drz_arc * (Gen.engine.datum_ops.ARCSEC_TO_RAD (α := α) : α)) (0.0 : α) (0.0 : α) (0.0 : α))
  return Gen.engine.datum_ops.EpochShift.toStep (α := α) ((Gen.engine.datum_ops.EpochShift.new (α := α)) frame #[tx, ty, tz] #[dtx, dty, dtz] t_epoch law)

@[nospecialize] def Gen.engine.datum_ops.molobadekas {α : Type} [Num α] (params : Gen.engine.Params) (frame : (Gen.engine.Frame α)) : (Except Gen.engine.CreateError (Gen.engine.Step α)) := do
  let t'1 ← (Gen.engine.datum_ops.convention_of (α := α)) params false
  let convention := t'1
  let t'2 ← (Gen.engine.datum_ops.optional_number (α := α)) params "s"
  let scale := t'2
  if (¬ ((Num.isFinite scale) = true)) ∨ (scale ≤ (-1.0e6 : α)) then
    throw (Gen.engine.CreateError.IllegalValue "s")
  let t'3 ← (Gen.engine.datum_ops.optional_number (α := α)) params "px"
  let px := t'3
  let t'4 ← (Gen.engine.datum_ops.optional_number (α := α)) params "py"
  let py := t'4
  let t'5 ← (Gen.engine.datum_ops.optional_number (α := α)) params "pz"
  let pz := t'5
  let mut t'6 : Gen.engine.datum_ops.AngleLaw := default
  let t'7 ← (Gen.engine.datum_ops.switch (α := α)) params "exact"
  match t'7 with
  | some Gen.engine.datum_ops.Switch.On =>
    t'6 := Gen.engine.datum_ops.AngleLaw.Exact
  | _ =>
    t'6 := Gen.engine.datum_ops.AngleLaw.Linear
  let angles := t'6
  let t'8 ← (Gen.engine.datum_ops.optional_number (α := α)) params "x"
  let t'9 ← (Gen.engine.datum_ops.optional_number (α := α)) params "y"
  let t'10 ← (Gen.engine.datum_ops.optional_number (α := α)) params "z"
  let t'11 ← (Gen.engine.datum_ops.optional_number (α := α)) params "rx"
  let t'12 ← (Gen.engine.datum_ops.optional_number (α := α)) params "ry"
  let t'13 ← (Gen.engine.datum_ops.optional_number (α := α)) params "rz"
  return Gen.engine.datum_ops.EpochShift.toStep (α := α) ((Gen.engine.datum_ops.EpochShift.new (α := α)) frame #[t'8 + px, t'9 + py, t'10 + pz] (Array.replicate (Int.toNat (3 : Int)) (0.0 : α)) (0.0 : α) (Gen.engine.datum_ops.Law.Spatial angles convention scale (0.0 : α) (t'11 * (Gen.engine.datum_ops.ARCSEC_TO_RAD (α := α) : α)) (t'12 * (Gen.engine.datum_ops.ARCSEC_TO_RAD (α := α) : α)) (t'13 * (Gen.engine.datum_ops.ARCSEC_TO_RAD (α := α) : α)) (0.0 : α) (0.0 : α) (0.0 : α) px py pz))

@[nospecialize] def Gen.engine.datum_ops.build {α : Type} [Num α] (name : String) (params : Gen.engine.Params) (frame : (Gen.engine.Frame α)) : (Except Gen.engine.CreateError (Option (Gen.engine.Step α))) := do
  match name with
  | "helmert" =>
    let t'2 ← (Gen.engine.datum_ops.helmert (α := α)) params frame
    return some t'2
  | "molobadekas" =>
    let t'4 ← (Gen.engine.datum_ops.molobadekas (α := α)) params frame
    return some t'4
  | "molodensky" =>
    let t'6 ← (Gen.engine.datum_ops.molodensky (α := α)) params frame
    return some t'6
  | "webmerc" =>
    let t'8 ← (Gen.projections.webmerc_batch.wrap (α := α)) frame ((Gen.engine.classic_step (α := α)) frame (Gen.engine.datum_ops.WebMerc.toKernel (α := α) Gen.engine.datum_ops.WebMerc.mk))
    return some t'8
  | _ =>
    return none

end ProjModel
