-- Written by formal/extract from src/iso19111/transform_export.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.iso19111.equiv.s02
import ProjModel.Gen.iso19111.json.s00
import ProjModel.Gen.iso19111.model.s00
import ProjModel.Gen.iso19111.model.s01
import ProjModel.Gen.iso19111.niche.s00
import ProjModel.Gen.iso19111.niche.s02
import ProjModel.Gen.iso19111.pipeline.s00
import ProjModel.Gen.iso19111.pipeline.s01
import ProjModel.Gen.iso19111.projstring.s00
import ProjModel.Gen.iso19111.projstring.s02
import ProjModel.Gen.iso19111.transform_export.s00
import ProjModel.Gen.iso19111.transform_export.s01
import ProjModel.Gen.iso19111.transform_export.s02

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.iso19111.transform_export.axis_order_reversal {α : Type} [Num α] (source : (Option (Gen.iso19111.model.Crs α))) (target : (Option (Gen.iso19111.model.Crs α))) (formatter : Gen.iso19111.pipeline.PipelineFormatter) : (Except Gen.iso19111.model.FactoryError Gen.iso19111.pipeline.PipelineFormatter) := do
  let mut formatter := formatter
  let t'2 := Gen.iso19111.pipeline.PipelineFormatter.add_step (α := α) formatter "axisswap"
  formatter := t'2
  let t'4 := Gen.iso19111.pipeline.PipelineFormatter.add_param (α := α) formatter "order" "2,1"
  formatter := t'4
  let (some source'5, some target'6) := (source.bind (Gen.iso19111.projstring.geographic_of (α := α)), target.bind (Gen.iso19111.projstring.geographic_of (α := α)))
    | return formatter
  let source_unit := Gen.iso19111.model.Axis.unit' (α := α) (Rs.idx (Gen.iso19111.model.EllipsoidalCS.axes' (α := α) (Gen.iso19111.model.GeographicCRS.coordinate_system' (α := α) source'5)) (0 : Int))
  let target_unit := Gen.iso19111.model.Axis.unit' (α := α) (Rs.idx (Gen.iso19111.model.EllipsoidalCS.axes' (α := α) (Gen.iso19111.model.GeographicCRS.coordinate_system' (α := α) target'6)) (0 : Int))
  if ¬ (((Gen.iso19111.transform_export.units_equivalent (α := α)) source_unit target_unit) = true) then
    let t'8 := Gen.iso19111.pipeline.PipelineFormatter.add_step (α := α) formatter "unitconvert"
    formatter := t'8
    let t'10 := Gen.iso19111.pipeline.PipelineFormatter.add_param (α := α) formatter "xy_in" ((Gen.iso19111.transform_export.unit_text (α := α)) source_unit)
    formatter := t'10
    let t'12 := Gen.iso19111.pipeline.PipelineFormatter.add_param (α := α) formatter "xy_out" ((Gen.iso19111.transform_export.unit_text (α := α)) target_unit)
    formatter := t'12
  return formatter

@[nospecialize] def Gen.iso19111.transform_export.ellipsoid_steps {α : Type} [Num α] (ellipsoid : (Option (Gen.iso19111.model.Ellipsoid α))) (formatter : Gen.iso19111.pipeline.PipelineFormatter) : Gen.iso19111.pipeline.PipelineFormatter := Id.run do
  let mut formatter := formatter
  match ellipsoid with
  | some ellipsoid'1 =>
    for (key, value) in (Gen.iso19111.projstring.ellipsoid_params (α := α)) ellipsoid'1 do
      let t'4 := Gen.iso19111.pipeline.PipelineFormatter.add_param (α := α) formatter key value
      formatter := t'4
  | _ =>
    pure ()
  return formatter

@[nospecialize] def Gen.iso19111.transform_export.geocentric_frame {α : Type} [Num α] (crs : (Gen.iso19111.model.GeocentricCRS α)) : (Option (Gen.iso19111.model.GeodeticReferenceFrame α)) :=
  (Gen.iso19111.model.GeocentricCRS.datum' (α := α) crs).or (crs.ensemble.bind (Gen.iso19111.projstring.geodetic_member (α := α)))

@[nospecialize] def Gen.iso19111.transform_export.geographic_export {α : Type} [Num α] (crs : (Gen.iso19111.model.GeographicCRS α)) (formatter : Gen.iso19111.pipeline.PipelineFormatter) : (Except Gen.iso19111.model.FactoryError Gen.iso19111.pipeline.PipelineFormatter) := do
  let mut formatter := formatter
  let t'2 := Gen.iso19111.pipeline.PipelineFormatter.add_step (α := α) formatter "longlat"
  formatter := t'2
  let t'4 := Gen.iso19111.transform_export.ellipsoid_steps (α := α) ((Gen.iso19111.projstring.ellipsoid_of (α := α)) crs) formatter
  formatter := t'4
  match (Gen.iso19111.projstring.meridian_of (α := α)) crs with
  | some meridian =>
    match (Gen.iso19111.projstring.prime_meridian_params (α := α)) meridian with
    | some (key, value) =>
      let t'6 := Gen.iso19111.pipeline.PipelineFormatter.add_param (α := α) formatter key value
      formatter := t'6
    | _ =>
      pure ()
  | _ =>
    pure ()
  let t'9 := Gen.iso19111.transform_export.angular_unit_and_axis_swap (α := α) (Gen.iso19111.model.EllipsoidalCS.axes' (α := α) (Gen.iso19111.model.GeographicCRS.coordinate_system' (α := α) crs)) formatter
  match t'9 with
  | .ok t'8 =>
    formatter := t'8
  | .error _ => pure ()
  Except.map (fun _ => ()) t'9
  return formatter

@[nospecialize] def Gen.iso19111.transform_export.spherical_frame {α : Type} [Num α] (crs : (Gen.iso19111.model.SphericalGeodeticCRS α)) : (Option (Gen.iso19111.model.GeodeticReferenceFrame α)) :=
  crs.datum.or (crs.ensemble.bind (Gen.iso19111.projstring.geodetic_member (α := α)))

@[nospecialize] def Gen.iso19111.transform_export.geodetic_export {α : Type} [Num α] (geodetic : (Gen.iso19111.transform_export.Geodetic α)) (formatter : Gen.iso19111.pipeline.PipelineFormatter) : (Except Gen.iso19111.model.FactoryError Gen.iso19111.pipeline.PipelineFormatter) := do
  let mut formatter := formatter
  match geodetic with
  | Gen.iso19111.transform_export.Geodetic.Geographic geographic =>
    let t'4 := Gen.iso19111.transform_export.geographic_export (α := α) geographic formatter
    match t'4 with
    | .ok t'3 =>
      formatter := t'3
    | .error _ => pure ()
    Except.map (fun _ => ()) t'4
    return formatter
  | Gen.iso19111.transform_export.Geodetic.Geocentric geocentric =>
    let t'7 := Gen.iso19111.pipeline.PipelineFormatter.add_step (α := α) formatter "cart"
    formatter := t'7
    match (Gen.iso19111.transform_export.geocentric_frame (α := α)) geocentric with
    | some frame =>
      let t'9 := Gen.iso19111.transform_export.ellipsoid_steps (α := α) (some (Gen.iso19111.model.GeodeticReferenceFrame.ellipsoid' (α := α) frame)) formatter
      formatter := t'9
      match (Gen.iso19111.projstring.prime_meridian_params (α := α)) (Gen.iso19111.model.GeodeticReferenceFrame.prime_meridian' (α := α) frame) with
      | some (key, value) =>
        let t'11 := Gen.iso19111.pipeline.PipelineFormatter.add_param (α := α) formatter key value
        formatter := t'11
      | _ =>
        pure ()
    | _ =>
      pure ()
    let t'14 := Gen.iso19111.transform_export.geocentric_unit_steps (α := α) (Gen.iso19111.model.CartesianCS.axes' (α := α) (Gen.iso19111.model.GeocentricCRS.coordinate_system' (α := α) geocentric)) formatter
    match t'14 with
    | .ok t'13 =>
      formatter := t'13
    | .error _ => pure ()
    Except.map (fun _ => ()) t'14
    return formatter
  | Gen.iso19111.transform_export.Geodetic.Spherical spherical =>
    let t'17 := Gen.iso19111.pipeline.PipelineFormatter.add_step (α := α) formatter "geoc"
    formatter := t'17
    match (Gen.iso19111.transform_export.spherical_frame (α := α)) spherical with
    | some frame =>
      let t'19 := Gen.iso19111.transform_export.ellipsoid_steps (α := α) (some (Gen.iso19111.model.GeodeticReferenceFrame.ellipsoid' (α := α) frame)) formatter
      formatter := t'19
      match (Gen.iso19111.projstring.prime_meridian_params (α := α)) (Gen.iso19111.model.GeodeticReferenceFrame.prime_meridian' (α := α) frame) with
      | some (key, value) =>
        let t'21 := Gen.iso19111.pipeline.PipelineFormatter.add_param (α := α) formatter key value
        formatter := t'21
      | _ =>
        pure ()
    | _ =>
      pure ()
    let t'24 := Gen.iso19111.transform_export.angular_unit_and_axis_swap (α := α) (Gen.iso19111.model.SphericalCS.axes' (α := α) spherical.coordinate_system) formatter
    match t'24 with
    | .ok t'23 =>
      formatter := t'23
    | .error _ => pure ()
    Except.map (fun _ => ()) t'24
    return formatter

@[nospecialize] def Gen.iso19111.transform_export.geographic_geocentric_end {α : Type} [Num α] (geodetic : (Gen.iso19111.transform_export.Geodetic α)) (formatter : Gen.iso19111.pipeline.PipelineFormatter) : (Except Gen.iso19111.model.FactoryError Gen.iso19111.pipeline.PipelineFormatter) := do
  let mut formatter := formatter
  let t'1 := geodetic
  match t'1 with
  | Gen.iso19111.transform_export.Geodetic.Geographic geographic =>
    let zero_meridian := (Option.map (fun (meridian : (Gen.iso19111.model.PrimeMeridian α)) => ((Gen.iso19111.projstring.prime_meridian_params (α := α)) meridian).isNone) ((Gen.iso19111.projstring.meridian_of (α := α)) geographic)).getD true
    if zero_meridian = true then
      let t'5 := Gen.iso19111.transform_export.angular_unit_and_axis_swap (α := α) (Gen.iso19111.model.EllipsoidalCS.axes' (α := α) (Gen.iso19111.model.GeographicCRS.coordinate_system' (α := α) geographic)) formatter
      match t'5 with
      | .ok t'4 =>
        formatter := t'4
      | .error _ => pure ()
      Except.map (fun _ => ()) t'5
      return formatter
    else
      let t'8 := Gen.iso19111.transform_export.geodetic_export (α := α) geodetic formatter
      match t'8 with
      | .ok t'7 =>
        formatter := t'7
      | .error _ => pure ()
      Except.map (fun _ => ()) t'8
      return formatter
  | Gen.iso19111.transform_export.Geodetic.Spherical spherical =>
    if (((Gen.iso19111.projstring.spherical_omits_geoc (α := α)) spherical) = true) then
      let t'12 := Gen.iso19111.transform_export.angular_unit_and_axis_swap (α := α) (Gen.iso19111.model.SphericalCS.axes' (α := α) spherical.coordinate_system) formatter
      match t'12 with
      | .ok t'11 =>
        formatter := t'11
      | .error _ => pure ()
      Except.map (fun _ => ()) t'12
      return formatter
    else
      match t'1 with
      | other =>
        let t'16 := Gen.iso19111.transform_export.geodetic_export (α := α) other formatter
        match t'16 with
        | .ok t'15 =>
          formatter := t'15
        | .error _ => pure ()
        Except.map (fun _ => ()) t'16
        return formatter
  | _ =>
    match t'1 with
    | other =>
      let t'20 := Gen.iso19111.transform_export.geodetic_export (α := α) other formatter
      match t'20 with
      | .ok t'19 =>
        formatter := t'19
      | .error _ => pure ()
      Except.map (fun _ => ()) t'20
      return formatter

@[nospecialize] def Gen.iso19111.transform_export.geographic_geocentric {α : Type} [Num α] (source : (Option (Gen.iso19111.model.Crs α))) (target : (Option (Gen.iso19111.model.Crs α))) (formatter : Gen.iso19111.pipeline.PipelineFormatter) : (Except Gen.iso19111.model.FactoryError Gen.iso19111.pipeline.PipelineFormatter) := do
  let mut formatter := formatter
  let (some source'1, some target'2) := ((source.bind (Gen.iso19111.transform_export.bound_base (α := α))).bind (Gen.iso19111.transform_export.geodetic_front (α := α)), (target.bind (Gen.iso19111.transform_export.bound_base (α := α))).bind (Gen.iso19111.transform_export.geodetic_front (α := α)))
    | throw (Gen.iso19111.transform_export.invalid_geographic_geocentric (α := α))
  let source_geocentric := match source'1 with | Gen.iso19111.transform_export.Geodetic.Geocentric _ | Gen.iso19111.transform_export.Geodetic.Spherical _ => true | _ => false
  let source_geographic := match source'1 with | Gen.iso19111.transform_export.Geodetic.Geographic _ => true | _ => false
  let target_geocentric := match target'2 with | Gen.iso19111.transform_export.Geodetic.Geocentric _ | Gen.iso19111.transform_export.Geodetic.Spherical _ => true | _ => false
  let target_geographic := match target'2 with | Gen.iso19111.transform_export.Geodetic.Geographic _ => true | _ => false
  if ¬ (((source_geocentric = true) ∧ (target_geographic = true)) ∨ ((source_geographic = true) ∧ (target_geocentric = true))) then
    throw (Gen.iso19111.transform_export.invalid_geographic_geocentric (α := α))
  let t'4 := Gen.iso19111.pipeline.PipelineFormatter.start_inversion (α := α) formatter
  formatter := t'4
  let t'6 ← Gen.iso19111.transform_export.geographic_geocentric_end (α := α) source'1 formatter
  formatter := t'6
  let t'8 := Gen.iso19111.pipeline.PipelineFormatter.stop_inversion (α := α) formatter
  formatter := t'8
  let t'11 := Gen.iso19111.transform_export.geographic_geocentric_end (α := α) target'2 formatter
  match t'11 with
  | .ok t'10 =>
    formatter := t'10
  | .error _ => pure ()
  Except.map (fun _ => ()) t'11
  return formatter

@[nospecialize] def Gen.iso19111.transform_export.vertical_axis {α : Type} [Num α] (crs : (Option (Gen.iso19111.model.Crs α))) : (Option (Gen.iso19111.model.Axis α)) :=
  (let t'1 := crs; match t'1 with | some (Gen.iso19111.model.Crs.Vertical vertical) => some (Gen.iso19111.model.VerticalCS.axis' (α := α) (Gen.iso19111.model.VerticalCRS.coordinate_system' (α := α) vertical)) | some (Gen.iso19111.model.Crs.Derived derived) => (if ((Gen.iso19111.niche.DerivedCRS.kind (α := α) derived) = Gen.iso19111.niche.DerivedKind.Vertical) then (Rs.getO (Gen.iso19111.model.CoordinateSystem.axes (α := α) (Gen.iso19111.niche.DerivedCRS.coordinate_system' (α := α) derived)) 0) else (match t'1 with | _ => none)) | _ => (match t'1 with | _ => none))

@[nospecialize] def Gen.iso19111.transform_export.offset_axes.once {α : Type} [Num α] (rec' : ∀ (crs : (Gen.iso19111.model.Crs α)) (message : String), (Except Gen.iso19111.model.FactoryError (Array (Gen.iso19111.model.Axis α)))) (crs : (Gen.iso19111.model.Crs α)) (message : String) : (Except Gen.iso19111.model.FactoryError (Array (Gen.iso19111.model.Axis α))) :=
  (let refused := fun (_ : Unit) => Gen.iso19111.model.FactoryError.Format message; match crs with | Gen.iso19111.model.Crs.Geographic geographic | Gen.iso19111.model.Crs.Geodetic (Gen.iso19111.model.GeodeticCRS.Geographic geographic) => .ok (Gen.iso19111.model.EllipsoidalCS.axes' (α := α) (Gen.iso19111.model.GeographicCRS.coordinate_system' (α := α) geographic)) | Gen.iso19111.model.Crs.Derived derived => (match Gen.iso19111.niche.DerivedCRS.coordinate_system' (α := α) derived with | Gen.iso19111.model.CoordinateSystem.Ellipsoidal system => .ok (Gen.iso19111.model.EllipsoidalCS.axes' (α := α) system) | _ => .error (refused ())) | Gen.iso19111.model.Crs.Bound bound => (rec') (Gen.iso19111.model.BoundCRS.source_crs (α := α) bound) message | _ => .error (refused ()))

@[nospecialize] def Gen.iso19111.transform_export.offset_axes.deep {α : Type} [Num α] (n : Nat) : ∀ (crs : (Gen.iso19111.model.Crs α)) (message : String), (Except Gen.iso19111.model.FactoryError (Array (Gen.iso19111.model.Axis α))) :=
  match n with
  | 0 => fun crs message => default
  | n + 1 => fun crs message => Gen.iso19111.transform_export.offset_axes.once (α := α) (Gen.iso19111.transform_export.offset_axes.deep (α := α) n) crs message

@[nospecialize] def Gen.iso19111.transform_export.offset_axes {α : Type} [Num α] (crs : (Gen.iso19111.model.Crs α)) (message : String) : (Except Gen.iso19111.model.FactoryError (Array (Gen.iso19111.model.Axis α))) :=
  Gen.iso19111.transform_export.offset_axes.once (α := α) (Gen.iso19111.transform_export.offset_axes.deep (α := α) Rs.loopFuel) crs message

@[nospecialize] def Gen.iso19111.transform_export.geographic_offsets {α : Type} [Num α] (conversion : (Gen.iso19111.model.Conversion α)) (source : (Gen.iso19111.model.Crs α)) (target : (Gen.iso19111.model.Crs α)) (formatter : Gen.iso19111.pipeline.PipelineFormatter) : (Except Gen.iso19111.model.FactoryError Gen.iso19111.pipeline.PipelineFormatter) := do
  let mut formatter := formatter
  let three_d := decide (((Gen.iso19111.transform_export.conversion_method_code (α := α)) conversion) = (Gen.iso19111.transform_export.METHOD_GEOGRAPHIC3D_OFFSETS (α := α) : Int))
  let refused := if three_d = true then "Can apply Geographic 3D offsets only to GeographicCRS" else "Can apply Geographic 2D offsets only to GeographicCRS"
  let t'1 ← (Gen.iso19111.transform_export.offset_axes (α := α)) source refused
  let source_axes := t'1
  let t'2 ← (Gen.iso19111.transform_export.offset_axes (α := α)) target refused
  let target_axes := t'2
  let latitude := (Gen.iso19111.transform_export.parameter_numeric (α := α)) conversion (8601 : Int) (Gen.iso19111.transform_export.ARC_SECOND (α := α) : α)
  let longitude := (Gen.iso19111.transform_export.parameter_numeric (α := α)) conversion (8602 : Int) (Gen.iso19111.transform_export.ARC_SECOND (α := α) : α)
  let height := if three_d = true then ((Gen.iso19111.transform_export.parameter_si (α := α)) conversion (8603 : Int)) else (0.0 : α)
  let t'4 := Gen.iso19111.pipeline.PipelineFormatter.start_inversion (α := α) formatter
  formatter := t'4
  let t'6 ← Gen.iso19111.transform_export.angular_unit_and_axis_swap (α := α) source_axes formatter
  formatter := t'6
  let t'8 := Gen.iso19111.pipeline.PipelineFormatter.stop_inversion (α := α) formatter
  formatter := t'8
  if ((¬ Num.eq latitude (0.0 : α)) ∨ (¬ Num.eq longitude (0.0 : α))) ∨ (¬ Num.eq height (0.0 : α)) then
    let t'10 := Gen.iso19111.pipeline.PipelineFormatter.add_step (α := α) formatter "geogoffset"
    formatter := t'10
    let t'12 := Gen.iso19111.pipeline.PipelineFormatter.add_number (α := α) formatter "dlat" latitude
    formatter := t'12
    let t'14 := Gen.iso19111.pipeline.PipelineFormatter.add_number (α := α) formatter "dlon" longitude
    formatter := t'14
    if three_d = true then
      let t'16 := Gen.iso19111.pipeline.PipelineFormatter.add_number (α := α) formatter "dh" height
      formatter := t'16
  let t'19 := Gen.iso19111.transform_export.angular_unit_and_axis_swap (α := α) target_axes formatter
  match t'19 with
  | .ok t'18 =>
    formatter := t'18
  | .error _ => pure ()
  Except.map (fun _ => ()) t'19
  return formatter

@[nospecialize] def Gen.iso19111.transform_export.geocentric_ellipsoid_steps {α : Type} [Num α] (crs : (Gen.iso19111.model.Crs α)) (formatter : Gen.iso19111.pipeline.PipelineFormatter) : Gen.iso19111.pipeline.PipelineFormatter := Id.run do
  let mut formatter := formatter
  match (Gen.iso19111.transform_export.geodetic_direct (α := α)) crs with
  | some (Gen.iso19111.transform_export.Geodetic.Geocentric geocentric) =>
    let t'2 := Gen.iso19111.transform_export.ellipsoid_steps (α := α) (Option.map (Gen.iso19111.model.GeodeticReferenceFrame.ellipsoid' (α := α)) ((Gen.iso19111.transform_export.geocentric_frame (α := α)) geocentric)) formatter
    formatter := t'2
  | _ =>
    pure ()
  return formatter

@[nospecialize] def Gen.iso19111.transform_export.derived_axes {α : Type} [Num α] (derived : (Gen.iso19111.niche.DerivedCRS α)) : (Array (Gen.iso19111.model.Axis α)) :=
  match Gen.iso19111.niche.DerivedCRS.coordinate_system' (α := α) derived with | Gen.iso19111.model.CoordinateSystem.Ellipsoidal system => Gen.iso19111.model.EllipsoidalCS.axes' (α := α) system | _ => #[]

@[nospecialize] def Gen.iso19111.transform_export.derived_geographic {α : Type} [Num α] (crs : (Gen.iso19111.model.Crs α)) : (Option ((Gen.iso19111.niche.DerivedCRS α) × (Gen.iso19111.model.GeographicCRS α))) := Id.run do
  let Gen.iso19111.model.Crs.Derived derived := crs
    | return none
  if (Gen.iso19111.niche.DerivedCRS.kind (α := α) derived) ≠ Gen.iso19111.niche.DerivedKind.Geographic then
    return none
  return Option.map (fun (base : (Gen.iso19111.model.GeographicCRS α)) => (derived, base)) ((Gen.iso19111.projstring.geographic_of (α := α)) (Gen.iso19111.niche.DerivedCRS.base_crs (α := α) derived))

@[nospecialize] def Gen.iso19111.transform_export.extract_geographic {α : Type} [Num α] (crs : (Gen.iso19111.model.Crs α)) : (Option (Gen.iso19111.model.GeographicCRS α)) := do
  match crs with
  | Gen.iso19111.model.Crs.Compound compound =>
    let t'2 ← Rs.getO (Gen.iso19111.model.CompoundCRS.components' (α := α) compound) 0
    let first := t'2
    match first with
    | Gen.iso19111.model.Crs.Bound bound =>
      (Gen.iso19111.projstring.geographic_of (α := α)) (Gen.iso19111.model.BoundCRS.source_crs (α := α) bound)
    | other =>
      (Gen.iso19111.projstring.geographic_of (α := α)) other
  | Gen.iso19111.model.Crs.Bound bound =>
    (Gen.iso19111.projstring.geographic_of (α := α)) (Gen.iso19111.model.BoundCRS.source_crs (α := α) bound)
  | other =>
    (Gen.iso19111.projstring.geographic_of (α := α)) other

@[nospecialize] def Gen.iso19111.transform_export.geodetic_proj_based {α : Type} [Num α] (source : (Option (Gen.iso19111.model.Crs α))) (target : (Option (Gen.iso19111.model.Crs α))) (formatter : Gen.iso19111.pipeline.PipelineFormatter) : (Except Gen.iso19111.model.FactoryError Gen.iso19111.pipeline.PipelineFormatter) := do
  let mut formatter := formatter
  let (some source'4, some target'5) := (source.bind (Gen.iso19111.transform_export.extract_geographic (α := α)), target.bind (Gen.iso19111.transform_export.extract_geographic (α := α)))
    | let t'3 := Gen.iso19111.transform_export.geographic_geocentric (α := α) source target formatter
      match t'3 with
      | .ok t'2 =>
        formatter := t'2
      | .error _ => pure ()
      Except.map (fun _ => ()) t'3
      return formatter
  let t'7 := Gen.iso19111.pipeline.PipelineFormatter.start_inversion (α := α) formatter
  formatter := t'7
  let t'9 ← Gen.iso19111.transform_export.geographic_export (α := α) source'4 formatter
  formatter := t'9
  let t'11 := Gen.iso19111.pipeline.PipelineFormatter.stop_inversion (α := α) formatter
  formatter := t'11
  let t'14 := Gen.iso19111.transform_export.geographic_export (α := α) target'5 formatter
  match t'14 with
  | .ok t'13 =>
    formatter := t'13
  | .error _ => pure ()
  Except.map (fun _ => ()) t'14
  return formatter

@[nospecialize] def Gen.iso19111.transform_export.anchor_years {α : Type} [Num α] (crs : (Option (Gen.iso19111.model.Crs α))) (method : String) (role : String) : (Except Gen.iso19111.model.FactoryError α) :=
  Rs.okOr ((crs.bind (Gen.iso19111.equiv.geodetic_frame (α := α))).bind (fun (frame : (Gen.iso19111.model.GeodeticReferenceFrame α)) => Gen.iso19111.model.GeodeticReferenceFrame.anchor_epoch (α := α) frame)) (Gen.iso19111.model.FactoryError.Format ("For " ++ method ++ ", missing epoch for " ++ role ++ " CRS"))

@[nospecialize] def Gen.iso19111.transform_export.geographic_or_bound_base {α : Type} [Num α] (crs : (Gen.iso19111.model.Crs α)) : (Option (Gen.iso19111.model.GeographicCRS α)) :=
  match crs with | Gen.iso19111.model.Crs.Compound _ => none | Gen.iso19111.model.Crs.Bound bound => (Gen.iso19111.projstring.geographic_of (α := α)) (Gen.iso19111.model.BoundCRS.source_crs (α := α) bound) | other => (Gen.iso19111.projstring.geographic_of (α := α)) other

@[nospecialize] def Gen.iso19111.transform_export.geographic_offset {α : Type} [Num α] (operation : (Gen.iso19111.model.Transformation α)) (code : Int) (source : (Option (Gen.iso19111.model.Crs α))) (target : (Option (Gen.iso19111.model.Crs α))) (formatter : Gen.iso19111.pipeline.PipelineFormatter) : (Except Gen.iso19111.model.FactoryError Gen.iso19111.pipeline.PipelineFormatter) := do
  let mut formatter := formatter
  let height_code := (let t'1 := code; (let part__2 := t'1; if (part__2 = (Gen.iso19111.transform_export.METHOD_GEOGRAPHIC3D_OFFSETS (α := α) : Int)) then (some (8603 : Int)) else (let part__3 := t'1; if (part__3 = (Gen.iso19111.transform_export.METHOD_GEOGRAPHIC2D_WITH_HEIGHT_OFFSETS (α := α) : Int)) then (some (8604 : Int)) else (match t'1 with | _ => none))))
  let latitude := (Gen.iso19111.transform_export.numeric (α := α)) operation (8601 : Int) (Gen.iso19111.transform_export.ARC_SECOND (α := α) : α)
  let longitude := (Gen.iso19111.transform_export.numeric (α := α)) operation (8602 : Int) (Gen.iso19111.transform_export.ARC_SECOND (α := α) : α)
  let height := Option.map (fun (code'4 : Int) => (Gen.iso19111.transform_export.si_value (α := α)) operation code'4) height_code
  let refused := (let t'5 := code; (let part__6 := t'5; if (part__6 = (Gen.iso19111.transform_export.METHOD_GEOGRAPHIC3D_OFFSETS (α := α) : Int)) then "Can apply Geographic 3D offsets only to GeographicCRS" else (let part__7 := t'5; if (part__7 = (Gen.iso19111.transform_export.METHOD_GEOGRAPHIC2D_WITH_HEIGHT_OFFSETS (α := α) : Int)) then "Can apply Geographic 2D with height offsets only to GeographicCRS / CompoundCRS" else (match t'5 with | _ => "Can apply Geographic 2D offsets only to GeographicCRS"))))
  let not_geographic := fun (_ : Unit) => Gen.iso19111.model.FactoryError.Format refused
  let extract := if code = (Gen.iso19111.transform_export.METHOD_GEOGRAPHIC3D_OFFSETS (α := α) : Int) then (Gen.iso19111.transform_export.geographic_or_bound_base (α := α)) else (Gen.iso19111.transform_export.extract_geographic (α := α))
  let t'8 ← Rs.okOr (source.bind extract) (not_geographic ())
  let source'9 := t'8
  let t'10 ← Rs.okOr (target.bind extract) (not_geographic ())
  let target'11 := t'10
  let t'13 := Gen.iso19111.pipeline.PipelineFormatter.start_inversion (α := α) formatter
  formatter := t'13
  let t'15 ← Gen.iso19111.transform_export.angular_unit_and_axis_swap (α := α) (Gen.iso19111.model.EllipsoidalCS.axes' (α := α) (Gen.iso19111.model.GeographicCRS.coordinate_system' (α := α) source'9)) formatter
  formatter := t'15
  let t'17 := Gen.iso19111.pipeline.PipelineFormatter.stop_inversion (α := α) formatter
  formatter := t'17
  if ((¬ Num.eq latitude (0.0 : α)) ∨ (¬ Num.eq longitude (0.0 : α))) ∨ (((Option.map (fun (height'18 : α) => decide (¬ Num.eq height'18 (0.0 : α))) height).getD false) = true) then
    let t'20 := Gen.iso19111.pipeline.PipelineFormatter.add_step (α := α) formatter "geogoffset"
    formatter := t'20
    let t'22 := Gen.iso19111.pipeline.PipelineFormatter.add_number (α := α) formatter "dlat" latitude
    formatter := t'22
    let t'24 := Gen.iso19111.pipeline.PipelineFormatter.add_number (α := α) formatter "dlon" longitude
    formatter := t'24
    match height with
    | some height'25 =>
      let t'28 := Gen.iso19111.pipeline.PipelineFormatter.add_number (α := α) formatter "dh" height'25
      formatter := t'28
    | _ =>
      pure ()
  let t'32 := Gen.iso19111.transform_export.angular_unit_and_axis_swap (α := α) (Gen.iso19111.model.EllipsoidalCS.axes' (α := α) (Gen.iso19111.model.GeographicCRS.coordinate_system' (α := α) target'11)) formatter
  match t'32 with
  | .ok t'31 =>
    formatter := t'31
  | .error _ => pure ()
  Except.map (fun _ => ()) t'32
  return formatter

@[nospecialize] def Gen.iso19111.transform_export.deformation_grid_shift {α : Type} [Num α] (operation : (Gen.iso19111.model.Transformation α)) (source : (Option (Gen.iso19111.model.Crs α))) (target : (Option (Gen.iso19111.model.Crs α))) (formatter : Gen.iso19111.pipeline.PipelineFormatter) : (Except Gen.iso19111.model.FactoryError (Bool × Gen.iso19111.pipeline.PipelineFormatter)) := do
  let mut formatter := formatter
  if ((Gen.iso19111.transform_export.epsg_method_code (α := α)) operation) ≠ (Gen.iso19111.transform_export.METHOD_NEW_ZEALAND_DEFORMATION_MODEL (α := α) : Int) then
    return (false, formatter)
  let some file := (Gen.iso19111.transform_export.file_by_code (α := α)) operation (Gen.iso19111.transform_export.PARAMETER_POINT_MOTION_VELOCITY_GRID_FILE (α := α) : Int)
    | return (false, formatter)
  let method := Gen.iso19111.model.OperationMethod.name' (α := α) (Gen.iso19111.model.Transformation.method' (α := α) operation)
  let t'1 ← Rs.okOr (source.bind (Gen.iso19111.projstring.geographic_of (α := α))) ((Gen.iso19111.transform_export.geographic_required (α := α)) method)
  let source'2 := t'1
  let t'3 ← Rs.okOr (target.bind (Gen.iso19111.projstring.geographic_of (α := α))) ((Gen.iso19111.transform_export.geographic_required (α := α)) method)
  let target'4 := t'3
  let t'6 := Gen.iso19111.pipeline.PipelineFormatter.start_inversion (α := α) formatter
  formatter := t'6
  let t'8 ← Gen.iso19111.transform_export.angular_unit_and_axis_swap (α := α) (Gen.iso19111.model.EllipsoidalCS.axes' (α := α) (Gen.iso19111.model.GeographicCRS.coordinate_system' (α := α) source'2)) formatter
  formatter := t'8
  let t'10 := Gen.iso19111.pipeline.PipelineFormatter.stop_inversion (α := α) formatter
  formatter := t'10
  let (source_year, target_year) := (Gen.iso19111.transform_export.set_step_years (α := α)) operation.source_epoch operation.target_epoch
  match source_year with
  | some year =>
    let t'13 := Gen.iso19111.transform_export.add_epoch_step (α := α) year formatter
    formatter := t'13
  | _ =>
    pure ()
  let model := Gen.iso19111.pipeline.PipelineFormatter.grid_name (α := α) formatter file
  let t'16 := Gen.iso19111.pipeline.PipelineFormatter.start_inversion (α := α) formatter
  formatter := t'16
  let t'18 := Gen.iso19111.pipeline.PipelineFormatter.add_step (α := α) formatter "defmodel"
  formatter := t'18
  let t'20 := Gen.iso19111.pipeline.PipelineFormatter.add_param (α := α) formatter "model" model
  formatter := t'20
  let t'22 := Gen.iso19111.pipeline.PipelineFormatter.stop_inversion (α := α) formatter
  formatter := t'22
  match target_year with
  | some year =>
    let t'25 := Gen.iso19111.transform_export.add_epoch_step (α := α) year formatter
    formatter := t'25
  | _ =>
    pure ()
  let t'28 ← Gen.iso19111.transform_export.angular_unit_and_axis_swap (α := α) (Gen.iso19111.model.EllipsoidalCS.axes' (α := α) (Gen.iso19111.model.GeographicCRS.coordinate_system' (α := α) target'4)) formatter
  formatter := t'28
  return (true, formatter)

@[nospecialize] def Gen.iso19111.transform_export.geoid_grid_shift {α : Type} [Num α] (operation : (Gen.iso19111.model.Transformation α)) (source : (Option (Gen.iso19111.model.Crs α))) (target : (Option (Gen.iso19111.model.Crs α))) (formatter : Gen.iso19111.pipeline.PipelineFormatter) : (Except Gen.iso19111.model.FactoryError (Bool × Gen.iso19111.pipeline.PipelineFormatter)) := do
  let mut formatter := formatter
  let code := (Gen.iso19111.transform_export.epsg_method_code (α := α)) operation
  let method := Gen.iso19111.model.OperationMethod.name' (α := α) (Gen.iso19111.model.Transformation.method' (α := α) operation)
  let by_name := Rs.startsWith (Rs.lower method) (Rs.pStr "geographic3d to gravityrelatedheight")
  if (¬ (by_name = true)) ∧ (¬ (((Gen.iso19111.transform_export.GEOG3D_TO_HEIGHT_METHODS (α := α) : (Array Int)).contains code) = true)) then
    return (false, formatter)
  let some file := (Gen.iso19111.transform_export.file_by_code (α := α)) operation (Gen.iso19111.transform_export.PARAMETER_GEOID_CORRECTION_FILENAME (α := α) : Int)
    | return (false, formatter)
  let t'1 ← Rs.okOr (source.bind (Gen.iso19111.transform_export.extract_geographic (α := α))) ((Gen.iso19111.transform_export.geographic_required (α := α)) method)
  let source'2 := t'1
  let t'3 ← Rs.okOr (target.bind (Gen.iso19111.transform_export.vertical_of (α := α))) (Gen.iso19111.model.FactoryError.Format ("Can apply " ++ method ++ " only to a target CRS that has a VerticalCRS"))
  let vertical := t'3
  let grid := Gen.iso19111.pipeline.PipelineFormatter.grid_name (α := α) formatter file
  let axes := Gen.iso19111.model.EllipsoidalCS.axes' (α := α) (Gen.iso19111.model.GeographicCRS.coordinate_system' (α := α) source'2)
  let with_horizontal := !(Gen.iso19111.pipeline.PipelineFormatter.omits_horizontal_in_vertical (α := α) formatter)
  if with_horizontal = true then
    let t'5 := Gen.iso19111.pipeline.PipelineFormatter.start_inversion (α := α) formatter
    formatter := t'5
    let t'7 ← Gen.iso19111.transform_export.horizontal_unit_and_axis_swap (α := α) axes formatter
    formatter := t'7
    let t'9 := Gen.iso19111.pipeline.PipelineFormatter.stop_inversion (α := α) formatter
    formatter := t'9
  let t'11 := Gen.iso19111.pipeline.PipelineFormatter.start_inversion (α := α) formatter
  formatter := t'11
  if (Rs.eqIgnoreCase (Gen.iso19111.model.Axis.direction' (α := α) (Gen.iso19111.model.VerticalCS.axis' (α := α) (Gen.iso19111.model.VerticalCRS.coordinate_system' (α := α) vertical))) "down") = true then
    let t'13 := Gen.iso19111.pipeline.PipelineFormatter.add_step (α := α) formatter "axisswap"
    formatter := t'13
    let t'15 := Gen.iso19111.pipeline.PipelineFormatter.add_param (α := α) formatter "order" "1,2,-3"
    formatter := t'15
  let t'17 := Gen.iso19111.pipeline.PipelineFormatter.add_step (α := α) formatter "vgridshift"
  formatter := t'17
  let t'19 := Gen.iso19111.pipeline.PipelineFormatter.add_param (α := α) formatter "grids" grid
  formatter := t'19
  let t'21 := Gen.iso19111.pipeline.PipelineFormatter.add_number (α := α) formatter "multiplier" (1.0 : α)
  formatter := t'21
  let t'23 := Gen.iso19111.pipeline.PipelineFormatter.stop_inversion (α := α) formatter
  formatter := t'23
  if with_horizontal = true then
    let t'25 ← Gen.iso19111.transform_export.horizontal_unit_and_axis_swap (α := α) axes formatter
    formatter := t'25
  return (true, formatter)

@[nospecialize] def Gen.iso19111.transform_export.horizontal_grid_shift {α : Type} [Num α] (operation : (Gen.iso19111.model.Transformation α)) (source : (Option (Gen.iso19111.model.Crs α))) (target : (Option (Gen.iso19111.model.Crs α))) (formatter : Gen.iso19111.pipeline.PipelineFormatter) : (Except Gen.iso19111.model.FactoryError (Bool × Gen.iso19111.pipeline.PipelineFormatter)) := do
  let mut formatter := formatter
  let method_name := Gen.iso19111.model.OperationMethod.name' (α := α) (Gen.iso19111.model.Transformation.method' (α := α) operation)
  let gtiff := (Gen.iso19111.transform_export.is_gtiff_method (α := α)) method_name
  let code := (let t'1 := (Gen.iso19111.transform_export.epsg_method_code (α := α)) operation; match t'1 with | 0 => (if ((Rs.eqIgnoreCase (Gen.iso19111.model.OperationMethod.name' (α := α) (Gen.iso19111.model.Transformation.method' (α := α) operation)) "CTABLE2") = true) then (Gen.iso19111.transform_export.METHOD_NTV2 (α := α) : Int) else (match t'1 with | code => code)) | _ => (match t'1 with | code => code))
  let mut t'2 : (Option String) := default
  if gtiff = true then
    t'2 := (((Gen.iso19111.transform_export.file_by_code (α := α)) operation (Gen.iso19111.transform_export.PARAMETER_LAT_LON_DIFFERENCE_FILE (α := α) : Int)).or ((Gen.iso19111.transform_export.file_by_name (α := α)) operation "Latitude and longitude difference file")).or ((Gen.iso19111.transform_export.file_by_name (α := α)) operation "Latitude, longitude and ellipsoidal height difference file")
  else
    let t'3 := code
    let part__4 := t'3
    if ((part__4 = (Gen.iso19111.transform_export.METHOD_NTV1 (α := α) : Int)) ∨ (part__4 = (Gen.iso19111.transform_export.METHOD_NTV2 (α := α) : Int))) then
      t'2 := ((Gen.iso19111.transform_export.file_by_code (α := α)) operation (Gen.iso19111.transform_export.PARAMETER_LAT_LON_DIFFERENCE_FILE (α := α) : Int)).or ((Gen.iso19111.transform_export.file_by_name (α := α)) operation "Latitude and longitude difference file")
    else
      let part__5 := t'3
      if ((part__5 = (Gen.iso19111.transform_export.METHOD_NADCON (α := α) : Int)) ∨ (part__5 = (Gen.iso19111.transform_export.METHOD_NADCON5_2D (α := α) : Int)) ∨ (part__5 = (Gen.iso19111.transform_export.METHOD_NADCON5_3D (α := α) : Int))) then
        t'2 := ((Gen.iso19111.transform_export.file_by_code (α := α)) operation (Gen.iso19111.transform_export.PARAMETER_LONGITUDE_DIFFERENCE_FILE (α := α) : Int)).bind (fun (_ : String) => (Gen.iso19111.transform_export.file_by_code (α := α)) operation (Gen.iso19111.transform_export.PARAMETER_LATITUDE_DIFFERENCE_FILE (α := α) : Int))
      else
        match t'3 with
        | _ =>
          return (false, formatter)
  let file := t'2
  let some file'7 := file
    | return (false, formatter)
  let method := Gen.iso19111.model.OperationMethod.name' (α := α) (Gen.iso19111.model.Transformation.method' (α := α) operation)
  let t'8 ← Rs.okOr (source.bind (Gen.iso19111.transform_export.extract_geographic (α := α))) ((Gen.iso19111.transform_export.geographic_required (α := α)) method)
  let source'9 := t'8
  let t'10 ← Rs.okOr (target.bind (Gen.iso19111.transform_export.extract_geographic (α := α))) ((Gen.iso19111.transform_export.geographic_required (α := α)) method)
  let target'11 := t'10
  let grid := Gen.iso19111.pipeline.PipelineFormatter.grid_name (α := α) formatter file'7
  let nadcon5 := if gtiff = true then (Rs.contains method_name (Rs.pStr "GENERAL_SHIFT_GTIFF")) else (decide ((code = (Gen.iso19111.transform_export.METHOD_NADCON5_2D (α := α) : Int)) ∨ (code = (Gen.iso19111.transform_export.METHOD_NADCON5_3D (α := α) : Int))))
  if ((¬ (gtiff = true)) ∧ (nadcon5 = true)) ∧ (grid = file'7) then
    return (false, formatter)
  let inverse := Gen.iso19111.pipeline.PipelineFormatter.grid_is_inverse (α := α) formatter file'7
  let t'13 := Gen.iso19111.pipeline.PipelineFormatter.start_inversion (α := α) formatter
  formatter := t'13
  let t'15 ← Gen.iso19111.transform_export.angular_unit_and_axis_swap (α := α) (Gen.iso19111.model.EllipsoidalCS.axes' (α := α) (Gen.iso19111.model.GeographicCRS.coordinate_system' (α := α) source'9)) formatter
  formatter := t'15
  let t'17 := Gen.iso19111.pipeline.PipelineFormatter.stop_inversion (α := α) formatter
  formatter := t'17
  if inverse = true then
    let t'19 := Gen.iso19111.pipeline.PipelineFormatter.start_inversion (α := α) formatter
    formatter := t'19
  if nadcon5 = true then
    let t'21 := Gen.iso19111.pipeline.PipelineFormatter.add_step (α := α) formatter "gridshift"
    formatter := t'21
    let three_d := if gtiff = true then ((Gen.iso19111.model.Transformation.parameters' (α := α) operation).any (fun (parameter : (Gen.iso19111.model.Parameter α)) => decide ((Gen.iso19111.model.Parameter.name' (α := α) parameter) = "Latitude, longitude and ellipsoidal height difference file"))) else (decide (code = (Gen.iso19111.transform_export.METHOD_NADCON5_3D (α := α) : Int)))
    if (three_d = true) ∧ ((Int.ofNat (Gen.iso19111.model.EllipsoidalCS.axes' (α := α) (Gen.iso19111.model.GeographicCRS.coordinate_system' (α := α) source'9)).size) = (2 : Int)) then
      let t'23 := Gen.iso19111.pipeline.PipelineFormatter.add_flag (α := α) formatter "no_z_transform"
      formatter := t'23
  else
    let t'25 := Gen.iso19111.pipeline.PipelineFormatter.add_step (α := α) formatter "hgridshift"
    formatter := t'25
  let t'27 := Gen.iso19111.pipeline.PipelineFormatter.add_param (α := α) formatter "grids" grid
  formatter := t'27
  if inverse = true then
    let t'29 := Gen.iso19111.pipeline.PipelineFormatter.stop_inversion (α := α) formatter
    formatter := t'29
  let t'31 ← Gen.iso19111.transform_export.angular_unit_and_axis_swap (α := α) (Gen.iso19111.model.EllipsoidalCS.axes' (α := α) (Gen.iso19111.model.GeographicCRS.coordinate_system' (α := α) target'11)) formatter
  formatter := t'31
  return (true, formatter)

@[nospecialize] def Gen.iso19111.transform_export.tin_shift {α : Type} [Num α] (operation : (Gen.iso19111.model.Transformation α)) (source : (Option (Gen.iso19111.model.Crs α))) (target : (Option (Gen.iso19111.model.Crs α))) (formatter : Gen.iso19111.pipeline.PipelineFormatter) : (Except Gen.iso19111.model.FactoryError (Bool × Gen.iso19111.pipeline.PipelineFormatter)) := do
  let mut formatter := formatter
  let code := (Gen.iso19111.transform_export.epsg_method_code (α := α)) operation
  if code = (Gen.iso19111.transform_export.METHOD_TIN_VERTICAL (α := α) : Int) then
    let method := Gen.iso19111.model.OperationMethod.name' (α := α) (Gen.iso19111.model.Transformation.method' (α := α) operation)
    if (¬ ((match source with | some (Gen.iso19111.model.Crs.Vertical _) => true | _ => false) = true)) ∨ (¬ ((match target with | some (Gen.iso19111.model.Crs.Vertical _) => true | _ => false) = true)) then
      throw (Gen.iso19111.model.FactoryError.Format ("Can apply " ++ method ++ " only to VerticalCRS"))
    let some file := (Gen.iso19111.transform_export.file_by_code (α := α)) operation (Gen.iso19111.transform_export.PARAMETER_TIN_OFFSET_FILE (α := α) : Int)
      | return (false, formatter)
    let inverse_method := Rs.startsWith method (Rs.pStr "Inverse of ")
    if inverse_method = true then
      let t'2 := Gen.iso19111.pipeline.PipelineFormatter.start_inversion (α := α) formatter
      formatter := t'2
    let t'4 := Gen.iso19111.pipeline.PipelineFormatter.add_step (α := α) formatter "tinshift"
    formatter := t'4
    let t'6 := Gen.iso19111.pipeline.PipelineFormatter.add_param (α := α) formatter "file" (Gen.iso19111.pipeline.PipelineFormatter.grid_name (α := α) formatter file)
    formatter := t'6
    if inverse_method = true then
      let t'8 := Gen.iso19111.pipeline.PipelineFormatter.stop_inversion (α := α) formatter
      formatter := t'8
    return (true, formatter)
  if code = (Gen.iso19111.transform_export.METHOD_TIN_CARTESIAN (α := α) : Int) then
    let some file := (Gen.iso19111.transform_export.file_by_code (α := α)) operation (Gen.iso19111.transform_export.PARAMETER_TIN_OFFSET_FILE (α := α) : Int)
      | return (false, formatter)
    let method := Gen.iso19111.model.OperationMethod.name' (α := α) (Gen.iso19111.model.Transformation.method' (α := α) operation)
    let mut t'9 : (Gen.iso19111.model.ProjectedCRS α) := default
    match source with
    | some (Gen.iso19111.model.Crs.Projected projected) =>
      t'9 := projected
    | _ =>
      throw (Gen.iso19111.model.FactoryError.Format ("Can apply " ++ method ++ " only to ProjectedCRS"))
    let source'12 := t'9
    let mut t'13 : (Gen.iso19111.model.ProjectedCRS α) := default
    match target with
    | some (Gen.iso19111.model.Crs.Projected projected) =>
      t'13 := projected
    | _ =>
      throw (Gen.iso19111.model.FactoryError.Format ("Can apply " ++ method ++ " only to ProjectedCRS"))
    let target'16 := t'13
    let t'18 := Gen.iso19111.pipeline.PipelineFormatter.start_inversion (α := α) formatter
    formatter := t'18
    let t'20 := Gen.iso19111.transform_export.projected_unit_and_axis_swap (α := α) source'12 formatter
    formatter := t'20
    let t'22 := Gen.iso19111.pipeline.PipelineFormatter.stop_inversion (α := α) formatter
    formatter := t'22
    let t'24 := Gen.iso19111.pipeline.PipelineFormatter.add_step (α := α) formatter "tinshift"
    formatter := t'24
    let t'26 := Gen.iso19111.pipeline.PipelineFormatter.add_param (α := α) formatter "file" (Gen.iso19111.pipeline.PipelineFormatter.grid_name (α := α) formatter file)
    formatter := t'26
    let t'28 := Gen.iso19111.transform_export.projected_unit_and_axis_swap (α := α) target'16 formatter
    formatter := t'28
    return (true, formatter)
  if code = (Gen.iso19111.transform_export.METHOD_TIN_GEOGRAPHIC2D (α := α) : Int) then
    let some file := (Gen.iso19111.transform_export.file_by_code (α := α)) operation (Gen.iso19111.transform_export.PARAMETER_TIN_OFFSET_FILE (α := α) : Int)
      | return (false, formatter)
    let method := Gen.iso19111.model.OperationMethod.name' (α := α) (Gen.iso19111.model.Transformation.method' (α := α) operation)
    let degrees := fun (crs : (Gen.iso19111.model.GeographicCRS α)) => (Option.map (fun (axis : (Gen.iso19111.model.Axis α)) => (Gen.iso19111.transform_export.units_equivalent (α := α)) (Gen.iso19111.model.Axis.unit' (α := α) axis) (Gen.iso19111.model.UnitOfMeasure.degree (α := α))) (Rs.getO (Gen.iso19111.model.EllipsoidalCS.axes' (α := α) (Gen.iso19111.model.GeographicCRS.coordinate_system' (α := α) crs)) 0)).getD false
    let t'29 ← Rs.okOr ((source.bind (Gen.iso19111.projstring.geographic_of (α := α))).filter (fun (crs : (Gen.iso19111.model.GeographicCRS α)) => degrees crs)) (Gen.iso19111.model.FactoryError.Format ("Can apply " ++ method ++ " only to source GeographicCRS with degree axis unit"))
    let source'30 := t'29
    let t'31 ← Rs.okOr ((target.bind (Gen.iso19111.projstring.geographic_of (α := α))).filter (fun (crs : (Gen.iso19111.model.GeographicCRS α)) => degrees crs)) (Gen.iso19111.model.FactoryError.Format ("Can apply " ++ method ++ " only to target GeographicCRS with degree axis unit"))
    let target'32 := t'31
    let t'34 := Gen.iso19111.pipeline.PipelineFormatter.start_inversion (α := α) formatter
    formatter := t'34
    let t'36 := Gen.iso19111.transform_export.axis_swap (α := α) (Gen.iso19111.model.EllipsoidalCS.axes' (α := α) (Gen.iso19111.model.GeographicCRS.coordinate_system' (α := α) source'30)) formatter
    formatter := t'36
    let t'38 := Gen.iso19111.pipeline.PipelineFormatter.stop_inversion (α := α) formatter
    formatter := t'38
    let t'40 := Gen.iso19111.pipeline.PipelineFormatter.add_step (α := α) formatter "tinshift"
    formatter := t'40
    let t'42 := Gen.iso19111.pipeline.PipelineFormatter.add_param (α := α) formatter "file" (Gen.iso19111.pipeline.PipelineFormatter.grid_name (α := α) formatter file)
    formatter := t'42
    let t'44 := Gen.iso19111.transform_export.axis_swap (α := α) (Gen.iso19111.model.EllipsoidalCS.axes' (α := α) (Gen.iso19111.model.GeographicCRS.coordinate_system' (α := α) target'32)) formatter
    formatter := t'44
    return (true, formatter)
  return (false, formatter)

@[nospecialize] def Gen.iso19111.transform_export.grid_shift {α : Type} [Num α] (operation : (Gen.iso19111.model.Transformation α)) (source : (Option (Gen.iso19111.model.Crs α))) (target : (Option (Gen.iso19111.model.Crs α))) (formatter : Gen.iso19111.pipeline.PipelineFormatter) : (Except Gen.iso19111.model.FactoryError (Bool × Gen.iso19111.pipeline.PipelineFormatter)) := do
  let mut formatter := formatter
  if ¬ ((Gen.iso19111.pipeline.PipelineFormatter.grid_steps' (α := α) formatter) = true) then
    return (false, formatter)
  let (t'1, t'2) ← Gen.iso19111.transform_export.horizontal_grid_shift (α := α) operation source target formatter
  formatter := t'2
  let mut t'3 : Bool := t'1
  if ¬ t'3 then
    let (t'4, t'5) ← Gen.iso19111.transform_export.geoid_grid_shift (α := α) operation source target formatter
    formatter := t'5
    t'3 := t'4
  let mut t'6 : Bool := t'3
  if ¬ t'6 then
    let (t'7, t'8) ← Gen.iso19111.transform_export.vertical_grid_shift (α := α) operation formatter
    formatter := t'8
    t'6 := t'7
  let mut t'9 : Bool := t'6
  if ¬ t'9 then
    let (t'10, t'11) ← Gen.iso19111.transform_export.deformation_grid_shift (α := α) operation source target formatter
    formatter := t'11
    t'9 := t'10
  let mut t'12 : Bool := t'9
  if ¬ t'12 then
    let (t'13, t'14) ← Gen.iso19111.transform_export.tin_shift (α := α) operation source target formatter
    formatter := t'14
    t'12 := t'13
  return (t'12, formatter)

@[nospecialize] def Gen.iso19111.transform_export.height_to_geog3d_grid_shift {α : Type} [Num α] (operation : (Gen.iso19111.model.Transformation α)) (target : (Option (Gen.iso19111.model.Crs α))) (formatter : Gen.iso19111.pipeline.PipelineFormatter) : (Except Gen.iso19111.model.FactoryError (Bool × Gen.iso19111.pipeline.PipelineFormatter)) := do
  let mut formatter := formatter
  let METHOD : String := "GravityRelatedHeight to Geographic3D"
  let name := Gen.iso19111.model.OperationMethod.name' (α := α) (Gen.iso19111.model.Transformation.method' (α := α) operation)
  let inverse_of := (Option.map (fun (rest : String) => Rs.eqIgnoreCase rest METHOD) (Rs.stripPrefix (Rs.lower name) (Rs.pStr "inverse of "))).getD false
  if (¬ ((Rs.eqIgnoreCase name METHOD) = true)) ∧ (¬ (inverse_of = true)) then
    return (false, formatter)
  let file := (Gen.iso19111.model.Transformation.parameters' (α := α) operation).findSome? (fun (parameter : (Gen.iso19111.model.Parameter α)) => (let is_file := (decide ((Gen.iso19111.model.Parameter.epsg_code (α := α) parameter) = (Gen.iso19111.transform_export.PARAMETER_GEOID_CORRECTION_FILENAME (α := α) : Int))) || (decide ((Gen.iso19111.model.Parameter.name' (α := α) parameter) = "Geoid (height correction) model file")); (let t'1 := Gen.iso19111.model.Parameter.value' (α := α) parameter; match t'1 with | Gen.iso19111.model.ParameterValue.Filename name'2 => (if (is_file = true) then (some name'2) else (match t'1 with | _ => none)) | _ => (match t'1 with | _ => none))))
  let some file'3 := file
    | return (false, formatter)
  let t'4 ← Rs.okOr (target.bind (Gen.iso19111.transform_export.extract_geographic (α := α))) ((Gen.iso19111.transform_export.geographic_required (α := α)) name)
  let target'5 := t'4
  let grid := Gen.iso19111.pipeline.PipelineFormatter.grid_name (α := α) formatter file'3
  let axes := Gen.iso19111.model.EllipsoidalCS.axes' (α := α) (Gen.iso19111.model.GeographicCRS.coordinate_system' (α := α) target'5)
  let with_horizontal := !(Gen.iso19111.pipeline.PipelineFormatter.omits_horizontal_in_vertical (α := α) formatter)
  if with_horizontal = true then
    let t'7 := Gen.iso19111.pipeline.PipelineFormatter.start_inversion (α := α) formatter
    formatter := t'7
    let t'9 ← Gen.iso19111.transform_export.horizontal_unit_and_axis_swap (α := α) axes formatter
    formatter := t'9
    let t'11 := Gen.iso19111.pipeline.PipelineFormatter.stop_inversion (α := α) formatter
    formatter := t'11
  if inverse_of = true then
    let t'13 := Gen.iso19111.pipeline.PipelineFormatter.start_inversion (α := α) formatter
    formatter := t'13
  let t'15 := Gen.iso19111.pipeline.PipelineFormatter.add_step (α := α) formatter "vgridshift"
  formatter := t'15
  let t'17 := Gen.iso19111.pipeline.PipelineFormatter.add_param (α := α) formatter "grids" grid
  formatter := t'17
  let t'19 := Gen.iso19111.pipeline.PipelineFormatter.add_number (α := α) formatter "multiplier" (1.0 : α)
  formatter := t'19
  if inverse_of = true then
    let t'21 := Gen.iso19111.pipeline.PipelineFormatter.stop_inversion (α := α) formatter
    formatter := t'21
  if with_horizontal = true then
    let t'23 ← Gen.iso19111.transform_export.horizontal_unit_and_axis_swap (α := α) axes formatter
    formatter := t'23
  return (true, formatter)

@[nospecialize] def Gen.iso19111.transform_export.longitude_rotation {α : Type} [Num α] (operation : (Gen.iso19111.model.Transformation α)) (source : (Option (Gen.iso19111.model.Crs α))) (target : (Option (Gen.iso19111.model.Crs α))) (formatter : Gen.iso19111.pipeline.PipelineFormatter) : (Except Gen.iso19111.model.FactoryError Gen.iso19111.pipeline.PipelineFormatter) := do
  let mut formatter := formatter
  let method := Gen.iso19111.model.OperationMethod.name' (α := α) (Gen.iso19111.model.Transformation.method' (α := α) operation)
  let not_geographic := fun (_ : Unit) => Gen.iso19111.model.FactoryError.Format ("Can apply " ++ method ++ " only to GeographicCRS")
  let t'1 ← Rs.okOr (source.bind (Gen.iso19111.transform_export.extract_geographic (α := α))) (not_geographic ())
  let source'2 := t'1
  let t'3 ← Rs.okOr (target.bind (Gen.iso19111.transform_export.extract_geographic (α := α))) (not_geographic ())
  let target'4 := t'3
  let (some source_ellipsoid, some target_ellipsoid) := ((Gen.iso19111.projstring.ellipsoid_of (α := α)) source'2, (Gen.iso19111.projstring.ellipsoid_of (α := α)) target'4)
    | throw (Gen.iso19111.model.FactoryError.Format ("Can apply " ++ method ++ " only to SRS with same ellipsoid"))
  if ¬ (((Gen.iso19111.transform_export.ellipsoids_equivalent (α := α)) source_ellipsoid target_ellipsoid) = true) then
    throw (Gen.iso19111.model.FactoryError.Format ("Can apply " ++ method ++ " only to SRS with same ellipsoid"))
  let offset := (Gen.iso19111.transform_export.numeric (α := α)) operation (8602 : Int) (Gen.iso19111.model.UnitOfMeasure.conversion_to_si (α := α) (Gen.iso19111.model.UnitOfMeasure.degree (α := α)))
  let t'6 := Gen.iso19111.pipeline.PipelineFormatter.start_inversion (α := α) formatter
  formatter := t'6
  let t'8 ← Gen.iso19111.transform_export.angular_unit_and_axis_swap (α := α) (Gen.iso19111.model.EllipsoidalCS.axes' (α := α) (Gen.iso19111.model.GeographicCRS.coordinate_system' (α := α) source'2)) formatter
  formatter := t'8
  let t'10 := Gen.iso19111.pipeline.PipelineFormatter.stop_inversion (α := α) formatter
  formatter := t'10
  let named := (if (decide (¬ Num.eq offset (0.0 : α))) then some ((Gen.iso19111.projstring.well_known_pm_name (α := α)) (Rs.toRadians (-offset))) else none).join
  match named with
  | some name =>
    let t'13 := Gen.iso19111.pipeline.PipelineFormatter.add_step (α := α) formatter "longlat"
    formatter := t'13
    let t'15 := Gen.iso19111.transform_export.ellipsoid_steps (α := α) (some source_ellipsoid) formatter
    formatter := t'15
    let t'17 := Gen.iso19111.pipeline.PipelineFormatter.add_param (α := α) formatter "pm" name
    formatter := t'17
  | _ =>
    let t'20 := Gen.iso19111.pipeline.PipelineFormatter.start_inversion (α := α) formatter
    formatter := t'20
    let t'22 := Gen.iso19111.pipeline.PipelineFormatter.add_step (α := α) formatter "longlat"
    formatter := t'22
    let t'24 := Gen.iso19111.transform_export.ellipsoid_steps (α := α) (some source_ellipsoid) formatter
    formatter := t'24
    match (Gen.iso19111.projstring.prime_meridian_radians_params (α := α)) (Rs.toRadians offset) with
    | some (key, value) =>
      let t'26 := Gen.iso19111.pipeline.PipelineFormatter.add_param (α := α) formatter key value
      formatter := t'26
    | _ =>
      pure ()
    let t'28 := Gen.iso19111.pipeline.PipelineFormatter.stop_inversion (α := α) formatter
    formatter := t'28
  let t'31 := Gen.iso19111.transform_export.angular_unit_and_axis_swap (α := α) (Gen.iso19111.model.EllipsoidalCS.axes' (α := α) (Gen.iso19111.model.GeographicCRS.coordinate_system' (α := α) target'4)) formatter
  match t'31 with
  | .ok t'30 =>
    formatter := t'30
  | .error _ => pure ()
  Except.map (fun _ => ()) t'31
  return formatter

@[nospecialize] def Gen.iso19111.transform_export.molodensky {α : Type} [Num α] (operation : (Gen.iso19111.model.Transformation α)) (source : (Option (Gen.iso19111.model.Crs α))) (target : (Option (Gen.iso19111.model.Crs α))) (formatter : Gen.iso19111.pipeline.PipelineFormatter) : (Except Gen.iso19111.model.FactoryError Gen.iso19111.pipeline.PipelineFormatter) := do
  let mut formatter := formatter
  let not_geographic := fun (_ : Unit) => Gen.iso19111.model.FactoryError.Format "Can apply Molodensky only to GeographicCRS"
  let t'1 ← Rs.okOr (source.bind (Gen.iso19111.projstring.geographic_of (α := α))) (not_geographic ())
  let source'2 := t'1
  let t'3 ← Rs.okOr (target.bind (Gen.iso19111.projstring.geographic_of (α := α))) (not_geographic ())
  let target'4 := t'3
  let t'6 := Gen.iso19111.pipeline.PipelineFormatter.start_inversion (α := α) formatter
  formatter := t'6
  let t'8 ← Gen.iso19111.transform_export.geographic_export (α := α) source'2 formatter
  formatter := t'8
  let t'10 := Gen.iso19111.pipeline.PipelineFormatter.stop_inversion (α := α) formatter
  formatter := t'10
  let t'12 := Gen.iso19111.pipeline.PipelineFormatter.add_step (α := α) formatter "molodensky"
  formatter := t'12
  let t'14 := Gen.iso19111.transform_export.ellipsoid_steps (α := α) ((Gen.iso19111.projstring.ellipsoid_of (α := α)) source'2) formatter
  formatter := t'14
  let t'16 := Gen.iso19111.pipeline.PipelineFormatter.add_number (α := α) formatter "dx" ((Gen.iso19111.transform_export.si_value (α := α)) operation (8605 : Int))
  formatter := t'16
  let t'18 := Gen.iso19111.pipeline.PipelineFormatter.add_number (α := α) formatter "dy" ((Gen.iso19111.transform_export.si_value (α := α)) operation (8606 : Int))
  formatter := t'18
  let t'20 := Gen.iso19111.pipeline.PipelineFormatter.add_number (α := α) formatter "dz" ((Gen.iso19111.transform_export.si_value (α := α)) operation (8607 : Int))
  formatter := t'20
  let t'22 := Gen.iso19111.pipeline.PipelineFormatter.add_number (α := α) formatter "da" ((Gen.iso19111.transform_export.si_value (α := α)) operation (8654 : Int))
  formatter := t'22
  let t'24 := Gen.iso19111.pipeline.PipelineFormatter.add_number (α := α) formatter "df" ((Gen.iso19111.transform_export.si_value (α := α)) operation (8655 : Int))
  formatter := t'24
  if (((Gen.iso19111.transform_export.epsg_method_code (α := α)) operation) = (Gen.iso19111.transform_export.METHOD_ABRIDGED_MOLODENSKY (α := α) : Int)) ∨ ((Rs.contains (Rs.lower (Gen.iso19111.model.OperationMethod.name' (α := α) (Gen.iso19111.model.Transformation.method' (α := α) operation))) (Rs.pStr "abridged")) = true) then
    let t'26 := Gen.iso19111.pipeline.PipelineFormatter.add_flag (α := α) formatter "abridged"
    formatter := t'26
  let t'29 := Gen.iso19111.transform_export.geographic_export (α := α) target'4 formatter
  match t'29 with
  | .ok t'28 =>
    formatter := t'28
  | .error _ => pure ()
  Except.map (fun _ => ()) t'29
  return formatter

@[nospecialize] def Gen.iso19111.transform_export.vertical_velocity_grid {α : Type} [Num α] (operation : (Gen.iso19111.model.Transformation α)) (source : (Option (Gen.iso19111.model.Crs α))) (target : (Option (Gen.iso19111.model.Crs α))) (formatter : Gen.iso19111.pipeline.PipelineFormatter) : (Except Gen.iso19111.model.FactoryError Gen.iso19111.pipeline.PipelineFormatter) := do
  let mut formatter := formatter
  let method := Gen.iso19111.model.OperationMethod.name' (α := α) (Gen.iso19111.model.Transformation.method' (α := α) operation)
  let t'1 ← Rs.okOr ((Gen.iso19111.model.Transformation.interpolation_crs (α := α) operation).bind (Gen.iso19111.projstring.geographic_of (α := α))) (Gen.iso19111.model.FactoryError.Format ("Can apply " ++ method ++ " only to a GeographicCRS interpolation CRS"))
  let interpolation := t'1
  let vertical_epoch := (fun (crs : (Option (Gen.iso19111.model.Crs α))) (role : String) => (do
          let t'2 ← Rs.okOr (crs.bind (Gen.iso19111.transform_export.vertical_of (α := α))) (Gen.iso19111.model.FactoryError.Format ("Can apply " ++ method ++ " only to a " ++ role ++ " VerticalCRS"))
          let vertical := t'2
          Rs.okOr ((Gen.iso19111.model.VerticalCRS.datum' (α := α) vertical).bind (fun (datum : (Gen.iso19111.model.VerticalReferenceFrame α)) => Gen.iso19111.model.VerticalReferenceFrame.anchor_epoch (α := α) datum)) (Gen.iso19111.model.FactoryError.Format ("For " ++ method ++ ", missing epoch for " ++ role ++ " CRS"))))
  let t'3 ← vertical_epoch source "source"
  let source_year := t'3
  let t'4 ← vertical_epoch target "target"
  let target_year := t'4
  let t'5 ← (Gen.iso19111.transform_export.velocity_grid_file (α := α)) operation
  let grid := Gen.iso19111.pipeline.PipelineFormatter.grid_name (α := α) formatter t'5
  let t'7 := Gen.iso19111.pipeline.PipelineFormatter.add_step (α := α) formatter "push"
  formatter := t'7
  let t'9 := Gen.iso19111.pipeline.PipelineFormatter.add_flag (α := α) formatter "v_1"
  formatter := t'9
  let t'11 := Gen.iso19111.pipeline.PipelineFormatter.add_flag (α := α) formatter "v_2"
  formatter := t'11
  let t'13 := Gen.iso19111.pipeline.PipelineFormatter.add_step (α := α) formatter "cart"
  formatter := t'13
  let t'15 := Gen.iso19111.transform_export.ellipsoid_steps (α := α) ((Gen.iso19111.projstring.ellipsoid_of (α := α)) interpolation) formatter
  formatter := t'15
  let t'17 := Gen.iso19111.pipeline.PipelineFormatter.add_step (α := α) formatter "deformation"
  formatter := t'17
  let t'19 := Gen.iso19111.pipeline.PipelineFormatter.add_number (α := α) formatter "dt" (target_year - source_year)
  formatter := t'19
  let t'21 := Gen.iso19111.pipeline.PipelineFormatter.add_param (α := α) formatter "grids" grid
  formatter := t'21
  let t'23 := Gen.iso19111.transform_export.ellipsoid_steps (α := α) ((Gen.iso19111.projstring.ellipsoid_of (α := α)) interpolation) formatter
  formatter := t'23
  let t'25 := Gen.iso19111.pipeline.PipelineFormatter.start_inversion (α := α) formatter
  formatter := t'25
  let t'27 := Gen.iso19111.pipeline.PipelineFormatter.add_step (α := α) formatter "cart"
  formatter := t'27
  let t'29 := Gen.iso19111.transform_export.ellipsoid_steps (α := α) ((Gen.iso19111.projstring.ellipsoid_of (α := α)) interpolation) formatter
  formatter := t'29
  let t'31 := Gen.iso19111.pipeline.PipelineFormatter.stop_inversion (α := α) formatter
  formatter := t'31
  let t'33 := Gen.iso19111.pipeline.PipelineFormatter.add_step (α := α) formatter "pop"
  formatter := t'33
  let t'35 := Gen.iso19111.pipeline.PipelineFormatter.add_flag (α := α) formatter "v_1"
  formatter := t'35
  let t'37 := Gen.iso19111.pipeline.PipelineFormatter.add_flag (α := α) formatter "v_2"
  formatter := t'37
  return formatter

@[nospecialize] def Gen.iso19111.transform_export.point_motion_velocity_grid {α : Type} [Num α] (operation : (Gen.iso19111.model.Transformation α)) (formatter : Gen.iso19111.pipeline.PipelineFormatter) : (Except Gen.iso19111.model.FactoryError Gen.iso19111.pipeline.PipelineFormatter) := do
  let mut formatter := formatter
  if ¬ ((decide ((((Gen.iso19111.transform_export.epsg_method_code (α := α)) operation) = (Gen.iso19111.transform_export.METHOD_POINT_MOTION_CANADA_NTV2_VEL (α := α) : Int)) ∨ (((Gen.iso19111.transform_export.epsg_method_code (α := α)) operation) = (Gen.iso19111.transform_export.METHOD_POINT_MOTION_GEOG3D_NEU_NTV2_VEL (α := α) : Int)) ∨ (((Gen.iso19111.transform_export.epsg_method_code (α := α)) operation) = (Gen.iso19111.transform_export.METHOD_POINT_MOTION_GEOCEN_NEU_GRAVSOFT (α := α) : Int)))) = true) then
    throw (Gen.iso19111.model.FactoryError.Format ("Unimplemented " ++ (Gen.iso19111.model.Transformation.name (α := α) operation)))
  let (some source_epoch, some target_epoch) := (Option.map (Gen.iso19111.json.rounded_epoch_in_decimal_year (α := α)) operation.source_epoch, Option.map (Gen.iso19111.json.rounded_epoch_in_decimal_year (α := α)) operation.target_epoch)
    | throw (Gen.iso19111.model.FactoryError.Format "CoordinateOperationNNPtr::_exportToPROJString() unimplemented when source coordinate epoch is missing")
  let t'1 ← (Gen.iso19111.transform_export.velocity_grid_file (α := α)) operation
  let grid := Gen.iso19111.pipeline.PipelineFormatter.grid_name (α := α) formatter t'1
  match Gen.iso19111.model.Transformation.source_crs (α := α) operation with
  | some (Gen.iso19111.model.Crs.Geodetic (Gen.iso19111.model.GeodeticCRS.Geocentric geocentric)) =>
    let t'4 := Gen.iso19111.pipeline.PipelineFormatter.add_step (α := α) formatter "set"
    formatter := t'4
    let t'6 := Gen.iso19111.pipeline.PipelineFormatter.add_number (α := α) formatter "v_4" source_epoch
    formatter := t'6
    let t'8 := Gen.iso19111.pipeline.PipelineFormatter.add_step (α := α) formatter "deformation"
    formatter := t'8
    let t'10 := Gen.iso19111.pipeline.PipelineFormatter.add_number (α := α) formatter "dt" (target_epoch - source_epoch)
    formatter := t'10
    let t'12 := Gen.iso19111.pipeline.PipelineFormatter.add_param (α := α) formatter "grids" grid
    formatter := t'12
    let t'14 := Gen.iso19111.transform_export.ellipsoid_steps (α := α) (Option.map (Gen.iso19111.model.GeodeticReferenceFrame.ellipsoid' (α := α)) (Gen.iso19111.model.GeocentricCRS.datum' (α := α) geocentric)) formatter
    formatter := t'14
    let t'16 := Gen.iso19111.pipeline.PipelineFormatter.add_step (α := α) formatter "set"
    formatter := t'16
    let t'18 := Gen.iso19111.pipeline.PipelineFormatter.add_number (α := α) formatter "v_4" target_epoch
    formatter := t'18
    return formatter
  | _ =>
    pure ()
  let t'20 ← Rs.okOr ((Gen.iso19111.model.Transformation.source_crs (α := α) operation).bind (Gen.iso19111.projstring.geographic_of (α := α))) (Gen.iso19111.model.FactoryError.Format "Can apply PointMotionOperation VelocityGrid only to GeodeticCRS")
  let source := t'20
  let axes := Gen.iso19111.model.EllipsoidalCS.axes' (α := α) (Gen.iso19111.model.GeographicCRS.coordinate_system' (α := α) source)
  let t'22 := Gen.iso19111.pipeline.PipelineFormatter.start_inversion (α := α) formatter
  formatter := t'22
  let t'24 ← Gen.iso19111.transform_export.angular_unit_and_axis_swap (α := α) axes formatter
  formatter := t'24
  let t'26 := Gen.iso19111.pipeline.PipelineFormatter.stop_inversion (α := α) formatter
  formatter := t'26
  let t'28 := Gen.iso19111.pipeline.PipelineFormatter.add_step (α := α) formatter "cart"
  formatter := t'28
  let t'30 := Gen.iso19111.transform_export.ellipsoid_steps (α := α) ((Gen.iso19111.projstring.ellipsoid_of (α := α)) source) formatter
  formatter := t'30
  let t'32 := Gen.iso19111.pipeline.PipelineFormatter.add_step (α := α) formatter "set"
  formatter := t'32
  let t'34 := Gen.iso19111.pipeline.PipelineFormatter.add_number (α := α) formatter "v_4" source_epoch
  formatter := t'34
  let t'36 := Gen.iso19111.pipeline.PipelineFormatter.add_flag (α := α) formatter "omit_fwd"
  formatter := t'36
  let t'38 := Gen.iso19111.pipeline.PipelineFormatter.add_step (α := α) formatter "deformation"
  formatter := t'38
  let t'40 := Gen.iso19111.pipeline.PipelineFormatter.add_number (α := α) formatter "dt" (target_epoch - source_epoch)
  formatter := t'40
  let t'42 := Gen.iso19111.pipeline.PipelineFormatter.add_param (α := α) formatter "grids" grid
  formatter := t'42
  let t'44 := Gen.iso19111.transform_export.ellipsoid_steps (α := α) ((Gen.iso19111.projstring.ellipsoid_of (α := α)) source) formatter
  formatter := t'44
  let t'46 := Gen.iso19111.pipeline.PipelineFormatter.add_step (α := α) formatter "set"
  formatter := t'46
  let t'48 := Gen.iso19111.pipeline.PipelineFormatter.add_number (α := α) formatter "v_4" target_epoch
  formatter := t'48
  let t'50 := Gen.iso19111.pipeline.PipelineFormatter.add_flag (α := α) formatter "omit_inv"
  formatter := t'50
  let t'52 := Gen.iso19111.pipeline.PipelineFormatter.start_inversion (α := α) formatter
  formatter := t'52
  let t'54 := Gen.iso19111.pipeline.PipelineFormatter.add_step (α := α) formatter "cart"
  formatter := t'54
  let t'56 := Gen.iso19111.transform_export.ellipsoid_steps (α := α) ((Gen.iso19111.projstring.ellipsoid_of (α := α)) source) formatter
  formatter := t'56
  let t'58 := Gen.iso19111.pipeline.PipelineFormatter.stop_inversion (α := α) formatter
  formatter := t'58
  let t'61 := Gen.iso19111.transform_export.angular_unit_and_axis_swap (α := α) axes formatter
  match t'61 with
  | .ok t'60 =>
    formatter := t'60
  | .error _ => pure ()
  Except.map (fun _ => ()) t'61
  return formatter

@[nospecialize] def Gen.iso19111.transform_export.interpolation_axes {α : Type} [Num α] (interpolation : (Gen.iso19111.model.Crs α)) (formatter : Gen.iso19111.pipeline.PipelineFormatter) : (Except Gen.iso19111.model.FactoryError Gen.iso19111.pipeline.PipelineFormatter) := do
  let mut formatter := formatter
  match (Gen.iso19111.transform_export.extract_geographic (α := α)) interpolation with
  | some geographic =>
    let t'3 := Gen.iso19111.transform_export.angular_unit_and_axis_swap (α := α) (Gen.iso19111.model.EllipsoidalCS.axes' (α := α) (Gen.iso19111.model.GeographicCRS.coordinate_system' (α := α) geographic)) formatter
    match t'3 with
    | .ok t'2 =>
      formatter := t'2
    | .error _ => pure ()
    Except.map (fun _ => ()) t'3
    return formatter
  | _ =>
    pure ()
  match interpolation with
  | Gen.iso19111.model.Crs.Projected projected =>
    let t'6 := Gen.iso19111.transform_export.projected_unit_and_axis_swap (α := α) projected formatter
    formatter := t'6
  | _ =>
    pure ()
  return formatter

end ProjModel
