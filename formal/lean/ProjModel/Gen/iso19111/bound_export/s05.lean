-- Written by formal/extract from src/iso19111/bound_export.rs, src/iso19111/model.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.iso19111.bound.s02
import ProjModel.Gen.iso19111.bound.s04
import ProjModel.Gen.iso19111.bound_export.s00
import ProjModel.Gen.iso19111.factory.s03
import ProjModel.Gen.iso19111.model.s00
import ProjModel.Gen.iso19111.model.s01
import ProjModel.Gen.iso19111.model.s03
import ProjModel.Gen.iso19111.model.s04
import ProjModel.Gen.iso19111.projstring.s00
import ProjModel.Gen.iso19111.projstring.s02
import ProjModel.Gen.iso19111.projstring.s04
import ProjModel.Gen.iso19111.select.s04

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.iso19111.bound_export.horizontal_grids {α : Type} [Num α] (hub : (Gen.iso19111.model.Crs α)) (transformation : (Option (Gen.iso19111.model.Transformation α))) : (Option String) := do
  if ¬ ((Rs.eqIgnoreCase (Gen.iso19111.model.Crs.name (α := α) hub) "WGS 84") = true) then
    return (← none)
  let t'1 ← transformation
  Gen.iso19111.model.Transformation.nadgrids_filename (α := α) t'1

set_option genInjectivity false in
set_option genSizeOf false in
structure Gen.iso19111.bound_export.export_bound.Cycle (α : Type) [Num α] where
  iso19111_bound_export_export_bound : ∀ (bound : (Gen.iso19111.model.BoundCRS α)) (compound_geographic : (Option (Gen.iso19111.model.GeographicCRS α))) (db : (Option (Gen.iso19111.factory.DatabaseContext α))), (Except Gen.iso19111.model.FactoryError String)
  iso19111_bound_export_export_compound : ∀ (compound : (Gen.iso19111.model.CompoundCRS α)) (db : (Option (Gen.iso19111.factory.DatabaseContext α))), (Except Gen.iso19111.model.FactoryError String)
  iso19111_model_Crs_export_to_proj_string : ∀ (self : (Gen.iso19111.model.Crs α)), (Except Gen.iso19111.model.FactoryError String)
  iso19111_model_Crs_export_with : ∀ (self : (Gen.iso19111.model.Crs α)) (extras : (Gen.iso19111.projstring.ProjExtras α)), (Except Gen.iso19111.model.FactoryError String)

@[nospecialize] def Gen.iso19111.bound_export.export_bound.once {α : Type} [Num α] (rec' : Unit → Gen.iso19111.bound_export.export_bound.Cycle α) (bound : (Gen.iso19111.model.BoundCRS α)) (compound_geographic : (Option (Gen.iso19111.model.GeographicCRS α))) (db : (Option (Gen.iso19111.factory.DatabaseContext α))) : (Except Gen.iso19111.model.FactoryError String) := do
  let hub := Gen.iso19111.model.BoundCRS.target_crs (α := α) bound
  let transformation := match Gen.iso19111.model.BoundCRS.transformation' (α := α) bound with | Gen.iso19111.model.CoordinateOperation.Transformation transformation => some transformation | _ => none
  let mut t'1 : (Array (String × String)) := default
  match db with
  | some db'2 =>
    let t'4 ← (Gen.iso19111.select.proj_grid_names (α := α)) (Gen.iso19111.model.BoundCRS.transformation' (α := α) bound) db'2
    t'1 := t'4.map (fun ((official, proj, _) : (String × String × Bool)) => (official, proj))
  | none =>
    t'1 := #[]
  let renames := t'1
  let mut extras : (Gen.iso19111.projstring.ProjExtras α) := (default : (Gen.iso19111.projstring.ProjExtras α))
  match (Gen.iso19111.model.BoundCRS.source_crs (α := α) bound, transformation) with
  | (Gen.iso19111.model.Crs.Vertical _, some transformation'6) =>
    match Gen.iso19111.model.Transformation.height_to_geographic_3d_filename (α := α) transformation'6 with
    | some grid =>
      if (Rs.eqIgnoreCase (Gen.iso19111.model.Crs.name (α := α) hub) "WGS 84") = true then
        extras := ({ extras with geoid_grid := some grid } : (Gen.iso19111.projstring.ProjExtras α))
        extras := ({ extras with geoid_crs := "WGS84" } : (Gen.iso19111.projstring.ProjExtras α))
      else
        if ((Option.map (fun (geographic : (Gen.iso19111.model.GeographicCRS α)) => Rs.eqIgnoreCase (Gen.iso19111.model.Crs.name (α := α) hub) (Gen.iso19111.model.GeographicCRS.name (α := α) geographic)) compound_geographic).getD false) = true then
          extras := ({ extras with geoid_grid := some grid } : (Gen.iso19111.projstring.ProjExtras α))
          extras := ({ extras with geoid_crs := "horizontal_crs" } : (Gen.iso19111.projstring.ProjExtras α))
    | _ =>
      pure ()
  | _ =>
    pure ()
  if extras.geoid_grid.isNone = true then
    extras := ({ extras with nadgrids := Option.map (fun (grid : String) => (Gen.iso19111.bound_export.renamed (α := α)) grid renames) ((Gen.iso19111.bound_export.horizontal_grids (α := α)) hub transformation) } : (Gen.iso19111.projstring.ProjExtras α))
  if ((extras.geoid_grid.isNone = true) ∧ (extras.nadgrids.isNone = true)) ∧ (((Gen.iso19111.bound.hub_is_wgs84 (α := α)) hub) = true) then
    let mut t'9 : (Option (Array α)) := default
    match transformation with
    | some transformation'10 =>
      let t'12 ← Gen.iso19111.model.Transformation.towgs84_strict (α := α) transformation'10
      t'9 := t'12
    | none =>
      t'9 := none
    extras := ({ extras with towgs84 := t'9 } : (Gen.iso19111.projstring.ProjExtras α))
  (rec' ()).iso19111_model_Crs_export_with (Gen.iso19111.model.BoundCRS.source_crs (α := α) bound) extras

@[nospecialize] def Gen.iso19111.bound_export.export_compound.once {α : Type} [Num α] (rec' : Unit → Gen.iso19111.bound_export.export_bound.Cycle α) (compound : (Gen.iso19111.model.CompoundCRS α)) (db : (Option (Gen.iso19111.factory.DatabaseContext α))) : (Except Gen.iso19111.model.FactoryError String) := do
  let geographic := (Rs.getO (Gen.iso19111.model.CompoundCRS.components' (α := α) compound) 0).bind (Gen.iso19111.bound.extract_geographic (α := α))
  let mut parts : (Array String) := #[]
  for component in Gen.iso19111.model.CompoundCRS.components' (α := α) compound do
    let mut t'1 : String := default
    match component with
    | Gen.iso19111.model.Crs.Bound bound =>
      let t'3 ← ((rec' ()).iso19111_bound_export_export_bound) bound geographic db
      t'1 := t'3
    | other =>
      let t'5 ← (rec' ()).iso19111_model_Crs_export_to_proj_string other
      t'1 := t'5
    let text := t'1
    parts := parts.push ((Rs.stripSuffix text (Rs.pStr (Gen.iso19111.bound_export.TAIL (α := α) : String))).getD text)
  return (Rs.join parts " ") ++ (Gen.iso19111.bound_export.TAIL (α := α) : String)

@[nospecialize] def Gen.iso19111.model.Crs.export_to_proj_string.once {α : Type} [Num α] (rec' : Unit → Gen.iso19111.bound_export.export_bound.Cycle α) (self : (Gen.iso19111.model.Crs α)) : (Except Gen.iso19111.model.FactoryError String) :=
  (rec' ()).iso19111_model_Crs_export_with self (default : (Gen.iso19111.projstring.ProjExtras α))

@[nospecialize] def Gen.iso19111.model.Crs.export_with.once {α : Type} [Num α] (rec' : Unit → Gen.iso19111.bound_export.export_bound.Cycle α) (self : (Gen.iso19111.model.Crs α)) (extras : (Gen.iso19111.projstring.ProjExtras α)) : (Except Gen.iso19111.model.FactoryError String) :=
  match self with | Gen.iso19111.model.Crs.Geographic crs => .ok ((Gen.iso19111.projstring.geographic_proj (α := α)) crs extras) | Gen.iso19111.model.Crs.Geodetic crs => Gen.iso19111.model.GeodeticCRS.export_with (α := α) crs extras | Gen.iso19111.model.Crs.Projected crs => Gen.iso19111.model.ProjectedCRS.export_with (α := α) crs extras | Gen.iso19111.model.Crs.Vertical crs => .ok ((Gen.iso19111.projstring.vertical_proj (α := α)) crs extras) | Gen.iso19111.model.Crs.Bound crs => ((rec' ()).iso19111_bound_export_export_bound) crs none none | Gen.iso19111.model.Crs.Compound crs => ((rec' ()).iso19111_bound_export_export_compound) crs none | Gen.iso19111.model.Crs.Derived crs => (Gen.iso19111.projstring.derived_geographic_proj (α := α)) crs extras | _ => .error (Gen.iso19111.model.FactoryError.Format "this CRS kind has no PROJ string export")

@[nospecialize] def Gen.iso19111.bound_export.export_bound.deep {α : Type} [Num α] (n : Nat) : Unit → Gen.iso19111.bound_export.export_bound.Cycle α :=
  match n with
  | 0 => fun _ => {
      iso19111_bound_export_export_bound := fun bound compound_geographic db => default
      iso19111_bound_export_export_compound := fun compound db => default
      iso19111_model_Crs_export_to_proj_string := fun self => default
      iso19111_model_Crs_export_with := fun self extras => default
    }
  | n + 1 => fun _ => {
      iso19111_bound_export_export_bound := fun bound compound_geographic db => Gen.iso19111.bound_export.export_bound.once (α := α) (Gen.iso19111.bound_export.export_bound.deep (α := α) n) bound compound_geographic db
      iso19111_bound_export_export_compound := fun compound db => Gen.iso19111.bound_export.export_compound.once (α := α) (Gen.iso19111.bound_export.export_bound.deep (α := α) n) compound db
      iso19111_model_Crs_export_to_proj_string := fun self => Gen.iso19111.model.Crs.export_to_proj_string.once (α := α) (Gen.iso19111.bound_export.export_bound.deep (α := α) n) self
      iso19111_model_Crs_export_with := fun self extras => Gen.iso19111.model.Crs.export_with.once (α := α) (Gen.iso19111.bound_export.export_bound.deep (α := α) n) self extras
    }

@[nospecialize] def Gen.iso19111.bound_export.export_bound {α : Type} [Num α] (bound : (Gen.iso19111.model.BoundCRS α)) (compound_geographic : (Option (Gen.iso19111.model.GeographicCRS α))) (db : (Option (Gen.iso19111.factory.DatabaseContext α))) : (Except Gen.iso19111.model.FactoryError String) :=
  Gen.iso19111.bound_export.export_bound.once (α := α) (Gen.iso19111.bound_export.export_bound.deep (α := α) Rs.loopFuel) bound compound_geographic db

@[nospecialize] def Gen.iso19111.bound_export.export_compound {α : Type} [Num α] (compound : (Gen.iso19111.model.CompoundCRS α)) (db : (Option (Gen.iso19111.factory.DatabaseContext α))) : (Except Gen.iso19111.model.FactoryError String) :=
  Gen.iso19111.bound_export.export_compound.once (α := α) (Gen.iso19111.bound_export.export_bound.deep (α := α) Rs.loopFuel) compound db

@[nospecialize] def Gen.iso19111.model.Crs.export_to_proj_string {α : Type} [Num α] (self : (Gen.iso19111.model.Crs α)) : (Except Gen.iso19111.model.FactoryError String) :=
  Gen.iso19111.model.Crs.export_to_proj_string.once (α := α) (Gen.iso19111.bound_export.export_bound.deep (α := α) Rs.loopFuel) self

@[nospecialize] def Gen.iso19111.model.Crs.export_with {α : Type} [Num α] (self : (Gen.iso19111.model.Crs α)) (extras : (Gen.iso19111.projstring.ProjExtras α)) : (Except Gen.iso19111.model.FactoryError String) :=
  Gen.iso19111.model.Crs.export_with.once (α := α) (Gen.iso19111.bound_export.export_bound.deep (α := α) Rs.loopFuel) self extras

end ProjModel
