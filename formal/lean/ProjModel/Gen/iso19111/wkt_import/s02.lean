-- Written by formal/extract from src/iso19111/wkt_import.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.iso19111.equiv.s00
import ProjModel.Gen.iso19111.esri_parammap.s00
import ProjModel.Gen.iso19111.model.s00
import ProjModel.Gen.iso19111.model.s01
import ProjModel.Gen.iso19111.parammap.s01
import ProjModel.Gen.iso19111.wkt_import.s00
import ProjModel.Gen.iso19111.wkt_import.s01

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.iso19111.wkt_import.effective {α : Type} [Num α] (step : (Gen.iso19111.model.ConcatenatedStep α)) : ((Option (Gen.iso19111.model.Crs α)) × (Option (Gen.iso19111.model.Crs α))) :=
  (let (from', to) := (Gen.iso19111.model.CoordinateOperation.source_crs (α := α) step.operation, Gen.iso19111.model.CoordinateOperation.target_crs (α := α) step.operation); if step.reverse = true then (to, from') else (from', to))

@[nospecialize] def Gen.iso19111.wkt_import.Props.identified {α : Type} [Num α] (self : (Gen.iso19111.wkt_import.Props α)) : (Gen.iso19111.model.Identified α) := Id.run do
  let mut identified := ({ name := self.name, identifiers := self.identifiers, aliases := #[], remarks := self.remarks, deprecated := self.deprecated, domains := self.domains, anchor := none, anchor_epoch := none, publication_date := none, vertical_extent := none, extension_proj4 := if self.extension_proj4.isEmpty = true then none else (some self.extension_proj4), proj_method_override := none, original_compound := none, canonical_bound := none, allow_non_conformant_wkt1 := false, temporal_start := none, temporal_end := none, over := false } : (Gen.iso19111.model.Identified α))
  let PREFIX : String := "PROJ CRS string: "
  if identified.extension_proj4.isNone = true then
    match Rs.find identified.remarks (Rs.pStr PREFIX) with
    | some start =>
      let rest := Rs.sliceStr identified.remarks (start + (Rs.slen PREFIX)) (Rs.slen identified.remarks)
      let end' := (Rs.find rest (Rs.pStr ". ")).getD (Rs.slen rest)
      let extension := Rs.sliceStr rest 0 end'
      if ¬ (extension.isEmpty = true) then
        identified := ({ identified with extension_proj4 := some extension } : (Gen.iso19111.model.Identified α))
    | _ =>
      pure ()
  return identified

@[nospecialize] def Gen.iso19111.wkt_import.assign_parameter_codes {α : Type} [Num α] (method_code : String) (parameters : (Array (Gen.iso19111.model.Parameter α))) : (Array (Gen.iso19111.model.Parameter α)) := Id.run do
  let mut parameters := parameters
  let .ok code := Rs.parseInt (-(2 ^ 31)) (2 ^ 31 - 1) method_code
    | return parameters
  let some method := (Gen.iso19111.parammap.method_by_code (α := α)) code
    | return parameters
  for t'3 in Rs.rangeI 0 (Int.ofNat parameters.size) do
    let t'6 := t'3
    if ¬ ((Rs.idx parameters t'6).code.isEmpty = true) then
      continue
    let some known := method.params.find? (fun (known : Gen.iso19111.parammap.ParamMap) => (Gen.iso19111.wkt_import.same_parameter_name (α := α)) known.wkt2_name (Rs.idx parameters t'6).name)
      | continue
    parameters := Rs.setIdx parameters t'6 ({ (Rs.idx parameters t'6) with code := toString known.epsg_code } : (Gen.iso19111.model.Parameter α))
    if (Rs.idx parameters t'6).code_space.isEmpty = true then
      parameters := Rs.setIdx parameters t'6 ({ (Rs.idx parameters t'6) with code_space := "EPSG" } : (Gen.iso19111.model.Parameter α))
  return parameters

@[nospecialize] def Gen.iso19111.wkt_import.horizontal_geographic.once {α : Type} [Num α] (rec' : ∀ (crs : (Gen.iso19111.model.Crs α)), (Option (Gen.iso19111.model.GeographicCRS α))) (crs : (Gen.iso19111.model.Crs α)) : (Option (Gen.iso19111.model.GeographicCRS α)) :=
  match crs with | Gen.iso19111.model.Crs.Geographic geographic | Gen.iso19111.model.Crs.Geodetic (Gen.iso19111.model.GeodeticCRS.Geographic geographic) => some geographic | Gen.iso19111.model.Crs.Projected projected => (match Gen.iso19111.model.ProjectedCRS.base_crs (α := α) projected with | Gen.iso19111.model.GeodeticCRS.Geographic geographic => some geographic | _ => none) | Gen.iso19111.model.Crs.Bound bound => (rec') (Gen.iso19111.model.BoundCRS.source_crs (α := α) bound) | _ => none

@[nospecialize] def Gen.iso19111.wkt_import.horizontal_geographic.deep {α : Type} [Num α] (n : Nat) : ∀ (crs : (Gen.iso19111.model.Crs α)), (Option (Gen.iso19111.model.GeographicCRS α)) :=
  match n with
  | 0 => fun crs => default
  | n + 1 => fun crs => Gen.iso19111.wkt_import.horizontal_geographic.once (α := α) (Gen.iso19111.wkt_import.horizontal_geographic.deep (α := α) n) crs

@[nospecialize] def Gen.iso19111.wkt_import.horizontal_geographic {α : Type} [Num α] (crs : (Gen.iso19111.model.Crs α)) : (Option (Gen.iso19111.model.GeographicCRS α)) :=
  Gen.iso19111.wkt_import.horizontal_geographic.once (α := α) (Gen.iso19111.wkt_import.horizontal_geographic.deep (α := α) Rs.loopFuel) crs

@[nospecialize] def Gen.iso19111.wkt_import.add_height_axis.once {α : Type} [Num α] (rec' : ∀ (crs : (Gen.iso19111.model.Crs α)) (axis : (Gen.iso19111.model.Axis α)) (new_name : String), (Gen.iso19111.model.Crs α)) (crs : (Gen.iso19111.model.Crs α)) (axis : (Gen.iso19111.model.Axis α)) (new_name : String) : (Gen.iso19111.model.Crs α) := Id.run do
  let mut crs := crs
  match crs with
  | Gen.iso19111.model.Crs.Geographic geographic =>
    let mut geographic := geographic
    if ¬ (new_name.isEmpty = true) then
      geographic := ({ geographic with identified := ({ geographic.identified with name := new_name } : (Gen.iso19111.model.Identified α)) } : (Gen.iso19111.model.GeographicCRS α))
      crs := Gen.iso19111.model.Crs.Geographic geographic
    if (Int.ofNat geographic.coordinate_system.axes.size) = (2 : Int) then
      geographic := ({ geographic with coordinate_system := ({ geographic.coordinate_system with axes := geographic.coordinate_system.axes.push axis } : (Gen.iso19111.model.EllipsoidalCS α)) } : (Gen.iso19111.model.GeographicCRS α))
      crs := Gen.iso19111.model.Crs.Geographic geographic
  | Gen.iso19111.model.Crs.Projected projected =>
    let mut projected := projected
    if ¬ (new_name.isEmpty = true) then
      projected := ({ projected with identified := ({ projected.identified with name := new_name } : (Gen.iso19111.model.Identified α)) } : (Gen.iso19111.model.ProjectedCRS α))
      crs := Gen.iso19111.model.Crs.Projected projected
    if (Int.ofNat projected.coordinate_system.axes.size) = (2 : Int) then
      projected := ({ projected with coordinate_system := ({ projected.coordinate_system with axes := projected.coordinate_system.axes.push axis } : (Gen.iso19111.model.CartesianCS α)) } : (Gen.iso19111.model.ProjectedCRS α))
      crs := Gen.iso19111.model.Crs.Projected projected
  | Gen.iso19111.model.Crs.Bound bound =>
    let mut bound := bound
    let t'5 := rec' bound.source axis new_name
    bound := ({ bound with source := t'5 } : (Gen.iso19111.model.BoundCRS α))
    crs := Gen.iso19111.model.Crs.Bound bound
  | _ =>
    pure ()
  return crs

@[nospecialize] def Gen.iso19111.wkt_import.add_height_axis.deep {α : Type} [Num α] (n : Nat) : ∀ (crs : (Gen.iso19111.model.Crs α)) (axis : (Gen.iso19111.model.Axis α)) (new_name : String), (Gen.iso19111.model.Crs α) :=
  match n with
  | 0 => fun crs axis new_name => default
  | n + 1 => fun crs axis new_name => Gen.iso19111.wkt_import.add_height_axis.once (α := α) (Gen.iso19111.wkt_import.add_height_axis.deep (α := α) n) crs axis new_name

@[nospecialize] def Gen.iso19111.wkt_import.add_height_axis {α : Type} [Num α] (crs : (Gen.iso19111.model.Crs α)) (axis : (Gen.iso19111.model.Axis α)) (new_name : String) : (Gen.iso19111.model.Crs α) :=
  Gen.iso19111.wkt_import.add_height_axis.once (α := α) (Gen.iso19111.wkt_import.add_height_axis.deep (α := α) Rs.loopFuel) crs axis new_name

@[nospecialize] def Gen.iso19111.wkt_import.attach_compound.once {α : Type} [Num α] (rec' : ∀ (crs : (Gen.iso19111.model.Crs α)) (compound : (Gen.iso19111.model.CompoundCRS α)), (Gen.iso19111.model.Crs α)) (crs : (Gen.iso19111.model.Crs α)) (compound : (Gen.iso19111.model.CompoundCRS α)) : (Gen.iso19111.model.Crs α) := Id.run do
  let mut crs := crs
  match crs with
  | Gen.iso19111.model.Crs.Geographic geographic =>
    let mut geographic := geographic
    geographic := ({ geographic with identified := ({ geographic.identified with original_compound := some compound } : (Gen.iso19111.model.Identified α)) } : (Gen.iso19111.model.GeographicCRS α))
    crs := Gen.iso19111.model.Crs.Geographic geographic
  | Gen.iso19111.model.Crs.Projected projected =>
    let mut projected := projected
    projected := ({ projected with identified := ({ projected.identified with original_compound := some compound } : (Gen.iso19111.model.Identified α)) } : (Gen.iso19111.model.ProjectedCRS α))
    crs := Gen.iso19111.model.Crs.Projected projected
  | Gen.iso19111.model.Crs.Bound bound =>
    let mut bound := bound
    let t'5 := rec' bound.source compound
    bound := ({ bound with source := t'5 } : (Gen.iso19111.model.BoundCRS α))
    crs := Gen.iso19111.model.Crs.Bound bound
  | _ =>
    pure ()
  return crs

@[nospecialize] def Gen.iso19111.wkt_import.attach_compound.deep {α : Type} [Num α] (n : Nat) : ∀ (crs : (Gen.iso19111.model.Crs α)) (compound : (Gen.iso19111.model.CompoundCRS α)), (Gen.iso19111.model.Crs α) :=
  match n with
  | 0 => fun crs compound => default
  | n + 1 => fun crs compound => Gen.iso19111.wkt_import.attach_compound.once (α := α) (Gen.iso19111.wkt_import.attach_compound.deep (α := α) n) crs compound

@[nospecialize] def Gen.iso19111.wkt_import.attach_compound {α : Type} [Num α] (crs : (Gen.iso19111.model.Crs α)) (compound : (Gen.iso19111.model.CompoundCRS α)) : (Gen.iso19111.model.Crs α) :=
  Gen.iso19111.wkt_import.attach_compound.once (α := α) (Gen.iso19111.wkt_import.attach_compound.deep (α := α) Rs.loopFuel) crs compound

@[nospecialize] def Gen.iso19111.wkt_import.default_up_axis.once {α : Type} [Num α] (rec' : ∀ (crs : (Gen.iso19111.model.Crs α)), (Gen.iso19111.model.Axis α)) (crs : (Gen.iso19111.model.Crs α)) : (Gen.iso19111.model.Axis α) := Id.run do
  let mut t'1 : (Gen.iso19111.model.UnitOfMeasure α) := default
  match crs with
  | Gen.iso19111.model.Crs.Projected projected =>
    t'1 := (Option.map (fun (axis : (Gen.iso19111.model.Axis α)) => Gen.iso19111.model.Axis.unit' (α := α) axis) (Rs.getO (Gen.iso19111.model.CartesianCS.axes' (α := α) (Gen.iso19111.model.ProjectedCRS.coordinate_system' (α := α) projected)) 0)).getD (Gen.iso19111.model.UnitOfMeasure.metre (α := α))
  | Gen.iso19111.model.Crs.Bound bound =>
    return (rec') (Gen.iso19111.model.BoundCRS.source_crs (α := α) bound)
  | _ =>
    t'1 := Gen.iso19111.model.UnitOfMeasure.metre (α := α)
  let unit := t'1
  return (Gen.iso19111.model.Axis.new (α := α)) "Ellipsoidal height" "h" "up" unit

@[nospecialize] def Gen.iso19111.wkt_import.default_up_axis.deep {α : Type} [Num α] (n : Nat) : ∀ (crs : (Gen.iso19111.model.Crs α)), (Gen.iso19111.model.Axis α) :=
  match n with
  | 0 => fun crs => default
  | n + 1 => fun crs => Gen.iso19111.wkt_import.default_up_axis.once (α := α) (Gen.iso19111.wkt_import.default_up_axis.deep (α := α) n) crs

@[nospecialize] def Gen.iso19111.wkt_import.default_up_axis {α : Type} [Num α] (crs : (Gen.iso19111.model.Crs α)) : (Gen.iso19111.model.Axis α) :=
  Gen.iso19111.wkt_import.default_up_axis.once (α := α) (Gen.iso19111.wkt_import.default_up_axis.deep (α := α) Rs.loopFuel) crs

@[nospecialize] def Gen.iso19111.wkt_import.projected_of.once {α : Type} [Num α] (rec' : ∀ (crs : (Gen.iso19111.model.Crs α)), (Option (Gen.iso19111.model.ProjectedCRS α))) (crs : (Gen.iso19111.model.Crs α)) : (Option (Gen.iso19111.model.ProjectedCRS α)) :=
  match crs with | Gen.iso19111.model.Crs.Projected projected => some projected | Gen.iso19111.model.Crs.Bound bound => (rec') (Gen.iso19111.model.BoundCRS.source_crs (α := α) bound) | _ => none

@[nospecialize] def Gen.iso19111.wkt_import.projected_of.deep {α : Type} [Num α] (n : Nat) : ∀ (crs : (Gen.iso19111.model.Crs α)), (Option (Gen.iso19111.model.ProjectedCRS α)) :=
  match n with
  | 0 => fun crs => default
  | n + 1 => fun crs => Gen.iso19111.wkt_import.projected_of.once (α := α) (Gen.iso19111.wkt_import.projected_of.deep (α := α) n) crs

@[nospecialize] def Gen.iso19111.wkt_import.projected_of {α : Type} [Num α] (crs : (Gen.iso19111.model.Crs α)) : (Option (Gen.iso19111.model.ProjectedCRS α)) :=
  Gen.iso19111.wkt_import.projected_of.once (α := α) (Gen.iso19111.wkt_import.projected_of.deep (α := α) Rs.loopFuel) crs

@[nospecialize] def Gen.iso19111.wkt_import.set_nonconformant.once {α : Type} [Num α] (rec' : ∀ (crs : (Gen.iso19111.model.Crs α)), (Gen.iso19111.model.Crs α)) (crs : (Gen.iso19111.model.Crs α)) : (Gen.iso19111.model.Crs α) := Id.run do
  let mut crs := crs
  match crs with
  | Gen.iso19111.model.Crs.Geographic geographic =>
    let mut geographic := geographic
    geographic := ({ geographic with identified := ({ geographic.identified with allow_non_conformant_wkt1 := true } : (Gen.iso19111.model.Identified α)) } : (Gen.iso19111.model.GeographicCRS α))
    crs := Gen.iso19111.model.Crs.Geographic geographic
  | Gen.iso19111.model.Crs.Projected projected =>
    let mut projected := projected
    projected := ({ projected with identified := ({ projected.identified with allow_non_conformant_wkt1 := true } : (Gen.iso19111.model.Identified α)) } : (Gen.iso19111.model.ProjectedCRS α))
    crs := Gen.iso19111.model.Crs.Projected projected
  | Gen.iso19111.model.Crs.Bound bound =>
    let mut bound := bound
    let t'5 := rec' bound.source
    bound := ({ bound with source := t'5 } : (Gen.iso19111.model.BoundCRS α))
    crs := Gen.iso19111.model.Crs.Bound bound
  | _ =>
    pure ()
  return crs

@[nospecialize] def Gen.iso19111.wkt_import.set_nonconformant.deep {α : Type} [Num α] (n : Nat) : ∀ (crs : (Gen.iso19111.model.Crs α)), (Gen.iso19111.model.Crs α) :=
  match n with
  | 0 => fun crs => default
  | n + 1 => fun crs => Gen.iso19111.wkt_import.set_nonconformant.once (α := α) (Gen.iso19111.wkt_import.set_nonconformant.deep (α := α) n) crs

@[nospecialize] def Gen.iso19111.wkt_import.set_nonconformant {α : Type} [Num α] (crs : (Gen.iso19111.model.Crs α)) : (Gen.iso19111.model.Crs α) :=
  Gen.iso19111.wkt_import.set_nonconformant.once (α := α) (Gen.iso19111.wkt_import.set_nonconformant.deep (α := α) Rs.loopFuel) crs

@[nospecialize] def Gen.iso19111.wkt_import.derived_projected {α : Type} [Num α] (crs : (Gen.iso19111.model.Crs α)) : (Option (Gen.iso19111.model.ProjectedCRS α)) :=
  match crs with | Gen.iso19111.model.Crs.Projected projected => some projected | Gen.iso19111.model.Crs.Compound compound => (match Rs.getO (Gen.iso19111.model.CompoundCRS.components' (α := α) compound) 0 with | some (Gen.iso19111.model.Crs.Projected projected) => some projected | _ => none) | _ => none

@[nospecialize] def Gen.iso19111.wkt_import.derived_base {α : Type} [Num α] (crs : (Gen.iso19111.model.Crs α)) : (Option (Gen.iso19111.model.Crs α)) :=
  Option.map (fun (projected : (Gen.iso19111.model.ProjectedCRS α)) => Gen.iso19111.model.Crs.from_GeodeticCRS (α := α) (Gen.iso19111.model.ProjectedCRS.base_crs (α := α) projected)) ((Gen.iso19111.wkt_import.derived_projected (α := α)) crs)

@[nospecialize] def Gen.iso19111.wkt_import.is_bare_axis_order_reversal {α : Type} [Num α] (operation : (Gen.iso19111.model.CoordinateOperation α)) : Bool :=
  match operation with | Gen.iso19111.model.CoordinateOperation.Conversion conversion => ((Gen.iso19111.model.Conversion.source_crs (α := α) conversion).isNone && (Gen.iso19111.model.Conversion.target_crs (α := α) conversion).isNone) && (match Gen.iso19111.model.OperationMethod.code' (α := α) (Gen.iso19111.model.Conversion.method' (α := α) conversion) with | "9843" | "9844" => true | _ => false) | _ => false

@[nospecialize] def Gen.iso19111.wkt_import.set_step_crss {α : Type} [Num α] (conversion : (Gen.iso19111.model.Conversion α)) (source : (Gen.iso19111.model.Crs α)) (target : (Gen.iso19111.model.Crs α)) : (Gen.iso19111.model.Conversion α) := Id.run do
  let mut conversion := conversion
  conversion := ({ conversion with source := some source } : (Gen.iso19111.model.Conversion α))
  conversion := ({ conversion with target := some target } : (Gen.iso19111.model.Conversion α))
  return conversion

@[nospecialize] def Gen.iso19111.wkt_import.set_operation_crss {α : Type} [Num α] (operation : (Gen.iso19111.model.CoordinateOperation α)) (source : (Gen.iso19111.model.Crs α)) (target : (Gen.iso19111.model.Crs α)) : (Gen.iso19111.model.CoordinateOperation α) := Id.run do
  let mut operation := operation
  match operation with
  | Gen.iso19111.model.CoordinateOperation.Conversion conversion =>
    let mut conversion := conversion
    let t'3 := Gen.iso19111.wkt_import.set_step_crss (α := α) conversion source target
    conversion := t'3
    operation := Gen.iso19111.model.CoordinateOperation.Conversion conversion
  | _ =>
    pure ()
  return operation

@[nospecialize] def Gen.iso19111.wkt_import.is_geographic_crs {α : Type} [Num α] (crs : (Gen.iso19111.model.Crs α)) : Bool :=
  match crs with | Gen.iso19111.model.Crs.Geographic _ | Gen.iso19111.model.Crs.Geodetic (Gen.iso19111.model.GeodeticCRS.Geographic _) => true | _ => false

@[nospecialize] def Gen.iso19111.wkt_import.leading_crs {α : Type} [Num α] (crs : (Gen.iso19111.model.Crs α)) : (Gen.iso19111.model.Crs α) :=
  match crs with | Gen.iso19111.model.Crs.Compound compound => (Rs.getO (Gen.iso19111.model.CompoundCRS.components' (α := α) compound) 0).getD crs | _ => crs

@[nospecialize] def Gen.iso19111.wkt_import.easting_northing {α : Type} [Num α] (unit : (Gen.iso19111.model.UnitOfMeasure α)) : (Gen.iso19111.model.CartesianCS α) :=
  ({ identified := Gen.iso19111.model.Identified.default' (α := α), axes := #[(Gen.iso19111.model.Axis.new (α := α)) "Easting" "E" "east" unit, (Gen.iso19111.model.Axis.new (α := α)) "Northing" "N" "north" unit] } : (Gen.iso19111.model.CartesianCS α))

@[nospecialize] def Gen.iso19111.wkt_import.geocentric_cs {α : Type} [Num α] (unit : (Gen.iso19111.model.UnitOfMeasure α)) : (Gen.iso19111.model.CartesianCS α) :=
  ({ identified := Gen.iso19111.model.Identified.default' (α := α), axes := #[(Gen.iso19111.model.Axis.new (α := α)) "Geocentric X" "X" "geocentricX" unit, (Gen.iso19111.model.Axis.new (α := α)) "Geocentric Y" "Y" "geocentricY" unit, (Gen.iso19111.model.Axis.new (α := α)) "Geocentric Z" "Z" "geocentricZ" unit] } : (Gen.iso19111.model.CartesianCS α))

@[nospecialize] def Gen.iso19111.wkt_import.latitude_longitude {α : Type} [Num α] (unit : (Gen.iso19111.model.UnitOfMeasure α)) : (Gen.iso19111.model.EllipsoidalCS α) :=
  ({ identified := Gen.iso19111.model.Identified.default' (α := α), axes := #[(Gen.iso19111.model.Axis.new (α := α)) "Latitude" "lat" "north" unit, (Gen.iso19111.model.Axis.new (α := α)) "Longitude" "lon" "east" unit] } : (Gen.iso19111.model.EllipsoidalCS α))

@[nospecialize] def Gen.iso19111.wkt_import.longitude_latitude {α : Type} [Num α] (unit : (Gen.iso19111.model.UnitOfMeasure α)) : (Gen.iso19111.model.EllipsoidalCS α) :=
  ({ identified := Gen.iso19111.model.Identified.default' (α := α), axes := #[(Gen.iso19111.model.Axis.new (α := α)) "Longitude" "lon" "east" unit, (Gen.iso19111.model.Axis.new (α := α)) "Latitude" "lat" "north" unit] } : (Gen.iso19111.model.EllipsoidalCS α))

@[nospecialize] def Gen.iso19111.wkt_import.longitude_latitude_height {α : Type} [Num α] (angular : (Gen.iso19111.model.UnitOfMeasure α)) (linear : (Gen.iso19111.model.UnitOfMeasure α)) : (Gen.iso19111.model.EllipsoidalCS α) :=
  ({ identified := Gen.iso19111.model.Identified.default' (α := α), axes := #[(Gen.iso19111.model.Axis.new (α := α)) "Longitude" "lon" "east" angular, (Gen.iso19111.model.Axis.new (α := α)) "Latitude" "lat" "north" angular, (Gen.iso19111.model.Axis.new (α := α)) "Ellipsoidal height" "h" "up" linear] } : (Gen.iso19111.model.EllipsoidalCS α))

@[nospecialize] def Gen.iso19111.wkt_import.greenwich {α : Type} [Num α] : (Gen.iso19111.model.PrimeMeridian α) :=
  Gen.iso19111.model.PrimeMeridian.greenwich (α := α)

@[nospecialize] def Gen.iso19111.wkt_import.bind_wkt1_parameters {α : Type} [Num α] (method_params : (Option (Array Gen.iso19111.parammap.ParamMap))) (parameters : (Array (Gen.iso19111.model.Parameter α))) : (Array (Option Gen.iso19111.parammap.ParamMap)) := Id.run do
  let some params := method_params
    | return Array.replicate (Int.toNat (Int.ofNat parameters.size)) none
  let mut chosen := Array.replicate (Int.toNat (Int.ofNat parameters.size)) none
  let mut used := Array.replicate (Int.toNat (Int.ofNat params.size)) false
  for (index, parameter) in parameters.mapIdx fun k x => ((k : Int), x) do
    if ¬ (parameter.code.isEmpty = true) then
      continue
    let some hit := (params.findIdx? (fun (param : Gen.iso19111.parammap.ParamMap) => (Option.map (fun (wkt1 : String) => (Gen.iso19111.equiv.equivalent_name (α := α)) wkt1 parameter.name) param.wkt1_name).getD false)).map Int.ofNat
      | continue
    if (Rs.idx used hit) = true then
      continue
    used := Rs.setIdx used hit true
    chosen := Rs.setIdx chosen index (some (Rs.idx params hit))
  for (index, parameter) in parameters.mapIdx fun k x => ((k : Int), x) do
    if ((Rs.idx chosen index).isSome = true) ∨ (¬ (parameter.code.isEmpty = true)) then
      continue
    let some hit := ((params.mapIdx fun k x => ((k : Int), x)).findIdx? (fun ((slot, param) : (Int × Gen.iso19111.parammap.ParamMap)) => (!(Rs.idx used slot)) && ((Option.map (fun (wkt1 : String) => (Gen.iso19111.equiv.are_equivalent_parameters (α := α)) wkt1 parameter.name) param.wkt1_name).getD false))).map Int.ofNat
      | continue
    used := Rs.setIdx used hit true
    chosen := Rs.setIdx chosen index (some (Rs.idx params hit))
  return chosen

@[nospecialize] def Gen.iso19111.wkt_import.reference_surface {α : Type} [Num α] (ellipsoid : (Option (Gen.iso19111.model.Ellipsoid α))) : Gen.iso19111.esri_parammap.ReferenceSurface :=
  if ((Option.map (Gen.iso19111.model.Ellipsoid.is_sphere (α := α)) ellipsoid).getD false) = true then Gen.iso19111.esri_parammap.ReferenceSurface.Sphere else Gen.iso19111.esri_parammap.ReferenceSurface.Ellipsoid

@[nospecialize] def Gen.iso19111.wkt_import.polar_pole_cs {α : Type} [Num α] (conversion : (Gen.iso19111.model.Conversion α)) (cs : (Gen.iso19111.model.CartesianCS α)) : (Option (Gen.iso19111.model.CartesianCS α)) := do
  let mut t'1 : (String × Bool) := default
  match conversion.method.code with
  | "9810" | "9820" =>
    t'1 := ("8801", true)
  | "9829" =>
    t'1 := ("8832", false)
  | _ =>
    return (← none)
  let (lat_code, pole_only) := t'1
  let t'5 ← conversion.parameters.find? (fun (parameter : (Gen.iso19111.model.Parameter α)) => decide (parameter.code = lat_code))
  let parameter := t'5
  let Gen.iso19111.model.ParameterValue.Measure measure := parameter.value
    | return (← none)
  let degrees := (measure.value * measure.unit.factor) / (Gen.iso19111.model.UnitOfMeasure.degree (α := α)).factor
  if (pole_only = true) ∧ ((Num.abs ((Num.abs degrees) - (90.0 : α))) ≥ (1.0e-10 : α)) then
    return (← none)
  let mut t'6 : String := default
  if degrees > (0.0 : α) then
    t'6 := "south"
  else
    if degrees < (0.0 : α) then
      t'6 := "north"
    else
      return (← none)
  let direction := t'6
  let t'7 ← Rs.getO cs.axes 0
  let unit := t'7.unit
  some ({ identified := Gen.iso19111.model.Identified.default' (α := α), axes := #[(Gen.iso19111.model.Axis.new (α := α)) "Easting" "E" direction unit, (Gen.iso19111.model.Axis.new (α := α)) "Northing" "N" direction unit] } : (Gen.iso19111.model.CartesianCS α))

@[nospecialize] def Gen.iso19111.wkt_import.conversion_has_foreign_parameter {α : Type} [Num α] (conversion : (Gen.iso19111.model.Conversion α)) : Bool := Id.run do
  let some method := (Rs.parseInt (-(2 ^ 31)) (2 ^ 31 - 1) (Gen.iso19111.model.OperationMethod.code' (α := α) (Gen.iso19111.model.Conversion.method' (α := α) conversion))).toOption.bind (Gen.iso19111.parammap.method_by_code (α := α))
    | return false
  return (Gen.iso19111.model.Conversion.parameters' (α := α) conversion).any (fun (parameter : (Gen.iso19111.model.Parameter α)) => (let code := (Rs.parseInt (-(2 ^ 31)) (2 ^ 31 - 1) (Gen.iso19111.model.Parameter.code' (α := α) parameter)).toOption.getD (0 : Int); !(method.params.any (fun (param : Gen.iso19111.parammap.ParamMap) => (((decide (param.epsg_code ≠ (0 : Int))) && (decide (code = param.epsg_code))) || ((Gen.iso19111.equiv.equivalent_name (α := α)) param.wkt2_name (Gen.iso19111.model.Parameter.name' (α := α) parameter))) || ((Option.map (fun (wkt1 : String) => (Gen.iso19111.equiv.equivalent_name (α := α)) wkt1 (Gen.iso19111.model.Parameter.name' (α := α) parameter)) param.wkt1_name).getD false)))))

@[nospecialize] def Gen.iso19111.wkt_import.greenwich_degree_geographic {α : Type} [Num α] (geographic : (Gen.iso19111.model.GeographicCRS α)) : Bool :=
  (let greenwich := (Option.map (fun (datum : (Gen.iso19111.model.GeodeticReferenceFrame α)) => decide ((Num.abs (Gen.iso19111.model.Measure.si_value (α := α) (Gen.iso19111.model.PrimeMeridian.longitude' (α := α) (Gen.iso19111.model.GeodeticReferenceFrame.prime_meridian' (α := α) datum)))) < (1.0e-12 : α))) (Gen.iso19111.model.GeographicCRS.datum' (α := α) geographic)).getD false; let degrees := (Option.map (fun (axis : (Gen.iso19111.model.Axis α)) => decide ((Gen.iso19111.model.UnitOfMeasure.name' (α := α) (Gen.iso19111.model.Axis.unit' (α := α) axis)) = "degree")) (Rs.getO (Gen.iso19111.model.EllipsoidalCS.axes' (α := α) (Gen.iso19111.model.GeographicCRS.coordinate_system' (α := α) geographic)) 0)).getD false; greenwich && degrees)

@[nospecialize] def Gen.iso19111.wkt_import.vertical_grid_source {α : Type} [Num α] (crs : (Gen.iso19111.model.VerticalCRS α)) : (Gen.iso19111.model.Crs α) := Id.run do
  let axis := Gen.iso19111.model.VerticalCS.axis' (α := α) (Gen.iso19111.model.VerticalCRS.coordinate_system' (α := α) crs)
  let metre_up := ((decide ((Gen.iso19111.model.Axis.direction' (α := α) axis) = "up")) && (decide ((Gen.iso19111.model.UnitOfMeasure.kind' (α := α) (Gen.iso19111.model.Axis.unit' (α := α) axis)) = Gen.iso19111.model.UnitKind.Linear))) && (decide ((Num.abs ((Gen.iso19111.model.UnitOfMeasure.conversion_to_si (α := α) (Gen.iso19111.model.Axis.unit' (α := α) axis)) - (1.0 : α))) < (1.0e-12 : α)))
  if metre_up = true then
    return Gen.iso19111.model.Crs.Vertical crs
  let mut name := Gen.iso19111.model.VerticalCRS.name (α := α) crs
  match Rs.stripSuffix name (Rs.pStr " (ftUS)") with
  | some stripped =>
    name := stripped
  | _ =>
    pure ()
  match Rs.stripSuffix name (Rs.pStr " depth") with
  | some stripped =>
    name := stripped
  | _ =>
    pure ()
  if ¬ ((Rs.endsWith name (Rs.pStr " height")) = true) then
    name := name ++ " height"
  let mut copy := crs
  copy := ({ copy with identified := ({ copy.identified with name := name } : (Gen.iso19111.model.Identified α)) } : (Gen.iso19111.model.VerticalCRS α))
  copy := ({ copy with identified := ({ copy.identified with identifiers := #[] } : (Gen.iso19111.model.Identified α)) } : (Gen.iso19111.model.VerticalCRS α))
  copy := ({ copy with coordinate_system := ({ copy.coordinate_system with axis := (Gen.iso19111.model.Axis.new (α := α)) "Gravity-related height" "H" "up" (Gen.iso19111.model.UnitOfMeasure.metre (α := α)) } : (Gen.iso19111.model.VerticalCS α)) } : (Gen.iso19111.model.VerticalCRS α))
  return Gen.iso19111.model.Crs.Vertical copy

@[nospecialize] def Gen.iso19111.wkt_import.promote_ellipsoidal_height {α : Type} [Num α] (geographic : (Gen.iso19111.model.GeographicCRS α)) (vertical : (Gen.iso19111.model.VerticalCRS α)) : (Gen.iso19111.model.GeographicCRS α) := Id.run do
  let mut geographic := geographic
  let down := decide ((Gen.iso19111.model.Axis.direction' (α := α) vertical.coordinate_system.axis) = "down")
  let (name, abbreviation, direction) := if down = true then ("Ellipsoidal depth", "d", "down") else ("Ellipsoidal height", "h", "up")
  geographic := ({ geographic with coordinate_system := ({ geographic.coordinate_system with axes := geographic.coordinate_system.axes.push ((Gen.iso19111.model.Axis.new (α := α)) name abbreviation direction (Gen.iso19111.model.Axis.unit' (α := α) vertical.coordinate_system.axis)) } : (Gen.iso19111.model.EllipsoidalCS α)) } : (Gen.iso19111.model.GeographicCRS α))
  return geographic

@[nospecialize] def Gen.iso19111.wkt_import.promote_projected_height {α : Type} [Num α] (projected : (Gen.iso19111.model.ProjectedCRS α)) (vertical : (Gen.iso19111.model.VerticalCRS α)) : (Gen.iso19111.model.ProjectedCRS α) := Id.run do
  let mut projected := projected
  let down := decide ((Gen.iso19111.model.Axis.direction' (α := α) vertical.coordinate_system.axis) = "down")
  let (name, abbreviation, direction) := if down = true then ("Ellipsoidal depth", "d", "down") else ("Ellipsoidal height", "h", "up")
  projected := ({ projected with coordinate_system := ({ projected.coordinate_system with axes := projected.coordinate_system.axes.push ((Gen.iso19111.model.Axis.new (α := α)) name abbreviation direction (Gen.iso19111.model.Axis.unit' (α := α) vertical.coordinate_system.axis)) } : (Gen.iso19111.model.CartesianCS α)) } : (Gen.iso19111.model.ProjectedCRS α))
  return projected

end ProjModel
