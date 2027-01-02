-- Written by formal/extract from src/iso19111/select.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.engine.s02
import ProjModel.Gen.iso19111.alternatives.s00
import ProjModel.Gen.iso19111.alternatives.s03
import ProjModel.Gen.iso19111.factory.s00
import ProjModel.Gen.iso19111.factory.s03
import ProjModel.Gen.iso19111.model.s00
import ProjModel.Gen.iso19111.model.s01
import ProjModel.Gen.iso19111.model.s03
import ProjModel.Gen.iso19111.select.s00
import ProjModel.Gen.iso19111.select.s02

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.iso19111.select.proj_grid_names {α : Type} [Num α] (operation : (Gen.iso19111.model.CoordinateOperation α)) (db : (Gen.iso19111.factory.DatabaseContext α)) : (Except Gen.iso19111.model.FactoryError (Array (String × String × Bool))) := do
  let mut renamed : (Array (String × String × Bool)) := #[]
  for grid in (Gen.iso19111.select.grid_names (α := α)) operation do
    let t'1 ← Gen.iso19111.factory.DatabaseContext.proj_grid_alternative (α := α) db grid
    match t'1 with
    | some (proj, inverse) =>
      renamed := renamed.push (grid, proj, inverse)
    | _ =>
      pure ()
  return renamed

@[nospecialize] def Gen.iso19111.select.etrs_pair {α : Type} [Num α] (operation : (Gen.iso19111.model.CoordinateOperation α)) : Bool := Id.run do
  let mut t'1 : ((Option (Gen.iso19111.model.Crs α)) × (Option (Gen.iso19111.model.Crs α))) := default
  match operation with
  | Gen.iso19111.model.CoordinateOperation.Transformation transformation =>
    t'1 := (Gen.iso19111.model.Transformation.source_crs (α := α) transformation, Gen.iso19111.model.Transformation.target_crs (α := α) transformation)
  | Gen.iso19111.model.CoordinateOperation.Concatenated concatenated =>
    t'1 := (((Gen.iso19111.model.ConcatenatedOperation.source_crs (α := α) concatenated).or (do
            let t'4 ← Rs.getO concatenated.steps 0
            Gen.iso19111.model.CoordinateOperation.source_crs (α := α) t'4.operation)), ((Gen.iso19111.model.ConcatenatedOperation.target_crs (α := α) concatenated).or (do
            let t'5 ← concatenated.steps.back?
            Gen.iso19111.model.CoordinateOperation.target_crs (α := α) t'5.operation)))
  | Gen.iso19111.model.CoordinateOperation.Conversion _ =>
    return false
  let (source, target) := t'1
  let starts := fun (crs : (Option (Gen.iso19111.model.Crs α))) => (Option.map (fun (crs'7 : (Gen.iso19111.model.Crs α)) => Rs.startsWith (Gen.iso19111.model.Crs.name (α := α) crs'7) (Rs.pStr "ETRS89-")) crs).getD false
  return (starts source) && (starts target)

inductive Gen.iso19111.select.Selection (α : Type) where
  | Single (f0 : (Gen.iso19111.select.BestOperation α))
  | Several (f0 : (Gen.iso19111.alternatives.Alternatives α))
deriving Inhabited

structure Gen.iso19111.select.Preparer (α : Type) where
  db : (Gen.iso19111.factory.DatabaseContext α)
  source : (Gen.iso19111.model.Crs α)
  target : (Gen.iso19111.model.Crs α)
  source_to_crs : (Option (Gen.engine.Operation α))
  target_to_crs : (Option (Gen.engine.Operation α))
  geocentric : Bool
  source_order : Gen.iso19111.alternatives.DegreeOrder
  target_order : Gen.iso19111.alternatives.DegreeOrder
  optional_grids_serve : Bool
deriving Inhabited

@[nospecialize] def Gen.iso19111.select.proj_grids {α : Type} [Num α] (operation : (Gen.iso19111.model.CoordinateOperation α)) (db : (Gen.iso19111.factory.DatabaseContext α)) : (Except Gen.iso19111.model.FactoryError (Array String)) := do
  let t'1 ← (Gen.iso19111.select.proj_grid_names (α := α)) operation db
  let renamed := t'1
  let mut names := ((Gen.iso19111.select.grid_names (α := α)) operation).map (fun (grid : String) => (Option.map (fun ((_, proj, _) : (String × String × Bool)) => proj) (renamed.find? (fun ((original, _, _) : (String × String × Bool)) => decide (original = grid)))).getD grid)
  names := Rs.sortBy Rs.cmpS names
  names := Rs.dedupBy (fun x y => decide (x = y)) names
  return names

@[nospecialize] def Gen.iso19111.select.lon_lat_base.once {α : Type} [Num α] (rec' : ∀ (crs : (Gen.iso19111.model.Crs α)), (Option (Gen.iso19111.model.Crs α))) (crs : (Gen.iso19111.model.Crs α)) : (Option (Gen.iso19111.model.Crs α)) := do
  let mut t'1 : (Gen.iso19111.model.GeographicCRS α) := default
  match crs with
  | Gen.iso19111.model.Crs.Geographic geographic | Gen.iso19111.model.Crs.Geodetic (Gen.iso19111.model.GeodeticCRS.Geographic geographic) =>
    t'1 := geographic
  | Gen.iso19111.model.Crs.Projected projected =>
    match Gen.iso19111.model.ProjectedCRS.base_crs (α := α) projected with
    | Gen.iso19111.model.GeodeticCRS.Geographic geographic =>
      t'1 := geographic
    | _ =>
      return (← none)
  | Gen.iso19111.model.Crs.DerivedProjected derived =>
    match Gen.iso19111.model.ProjectedCRS.base_crs (α := α) (Gen.iso19111.model.DerivedProjectedCRS.base_crs (α := α) derived) with
    | Gen.iso19111.model.GeodeticCRS.Geographic geographic =>
      t'1 := geographic
    | _ =>
      return (← none)
  | Gen.iso19111.model.Crs.Compound compound =>
    let t'10 ← (Gen.iso19111.model.CompoundCRS.components' (α := α) compound).findSome? (fun (component : (Gen.iso19111.model.Crs α)) => Gen.iso19111.model.Crs.extract_geographic_crs (α := α) component)
    t'1 := t'10
  | Gen.iso19111.model.Crs.Bound bound =>
    return (← (rec') (Gen.iso19111.model.BoundCRS.source_crs (α := α) bound))
  | Gen.iso19111.model.Crs.Geodetic _ =>
    return (← none)
  | _ =>
    return (← none)
  let geographic := t'1
  let t'14 ← Gen.iso19111.model.GeographicCRS.ellipsoid (α := α) geographic
  let ellipsoid := t'14
  let datum := (Gen.iso19111.model.GeodeticReferenceFrame.create (α := α)) "unnamed datum" ellipsoid (Gen.iso19111.model.PrimeMeridian.greenwich (α := α))
  Option.map Gen.iso19111.model.Crs.Geographic ((Gen.iso19111.model.GeographicCRS.create (α := α)) "unnamed crs" (some datum) none ((Gen.iso19111.model.EllipsoidalCS.create_longitude_latitude (α := α)) (Gen.iso19111.model.UnitOfMeasure.degree (α := α)))).toOption

@[nospecialize] def Gen.iso19111.select.lon_lat_base.deep {α : Type} [Num α] (n : Nat) : ∀ (crs : (Gen.iso19111.model.Crs α)), (Option (Gen.iso19111.model.Crs α)) :=
  match n with
  | 0 => fun crs => default
  | n + 1 => fun crs => Gen.iso19111.select.lon_lat_base.once (α := α) (Gen.iso19111.select.lon_lat_base.deep (α := α) n) crs

@[nospecialize] def Gen.iso19111.select.lon_lat_base {α : Type} [Num α] (crs : (Gen.iso19111.model.Crs α)) : (Option (Gen.iso19111.model.Crs α)) :=
  Gen.iso19111.select.lon_lat_base.once (α := α) (Gen.iso19111.select.lon_lat_base.deep (α := α) Rs.loopFuel) crs

@[nospecialize] def Gen.iso19111.select.reference_base {α : Type} [Num α] (crs : (Gen.iso19111.model.Crs α)) : (Option (Gen.iso19111.model.Crs α)) :=
  match crs with | Gen.iso19111.model.Crs.Geodetic (Gen.iso19111.model.GeodeticCRS.Geocentric _) => some crs | _ => (Gen.iso19111.select.lon_lat_base (α := α)) crs

@[nospecialize] def Gen.iso19111.select.area_of_interest_from_name {α : Type} [Num α] (name : String) : (Option (Gen.iso19111.model.ObjectDomain α)) := do
  let t'1 ← (Gen.iso19111.factory.DatabaseContext.create (α := α)).toOption
  let db := t'1
  let factory := (Gen.iso19111.factory.AuthorityFactory.create (α := α)) db ""
  let t'2 ← (Gen.iso19111.factory.AuthorityFactory.list_area_of_use_from_name (α := α) factory name Gen.iso19111.factory.NameMatch.Exact).toOption
  let mut matches' := t'2
  if (Int.ofNat matches'.size) ≠ (1 : Int) then
    let t'3 ← (Gen.iso19111.factory.AuthorityFactory.list_area_of_use_from_name (α := α) factory name Gen.iso19111.factory.NameMatch.Approximate).toOption
    matches' := t'3
  let t'4 := matches'
  let part__5 := t'4
  if ((part__5.size = 1)) then
    let authority := (Rs.idx part__5 0).1
    let code := (Rs.idx part__5 0).2
    (Gen.iso19111.factory.AuthorityFactory.create_extent (α := α) ((Gen.iso19111.factory.AuthorityFactory.create (α := α)) db authority) code).toOption
  else
    match t'4 with
    | _ =>
      none

structure Gen.iso19111.select.FacadeCandidates (α : Type) where
  items : (Array (Gen.iso19111.alternatives.Item α))
  first : (Gen.iso19111.model.CoordinateOperation α)
  source_axes : (Gen.iso19111.alternatives.SourceAxes α)
  target_axes : (Gen.iso19111.alternatives.SourceAxes α)
  first_axis : Gen.iso19111.alternatives.FirstAxis
  source : (Gen.iso19111.model.Crs α)
  target : (Gen.iso19111.model.Crs α)
deriving Inhabited

end ProjModel
