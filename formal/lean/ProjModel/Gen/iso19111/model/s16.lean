-- Written by formal/extract from src/iso19111/model.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.crs.s15
import ProjModel.Gen.iso19111.equiv.s00
import ProjModel.Gen.iso19111.factory.s03
import ProjModel.Gen.iso19111.model.s00
import ProjModel.Gen.iso19111.model.s01
import ProjModel.Gen.iso19111.model.s03

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

def Gen.iso19111.model.ProjectedCRS.demote_to_2d {α : Type} [Num α] (self : (Gen.iso19111.model.ProjectedCRS α)) (db : (Option (Gen.iso19111.factory.DatabaseContext α))) : (Gen.iso19111.model.ProjectedCRS α) := Id.run do
  if (Int.ofNat self.coordinate_system.axes.size) ≠ (3 : Int) then
    return self
  let base := match self.base with | Gen.iso19111.model.GeodeticCRS.Geographic crs => Gen.iso19111.model.GeodeticCRS.Geographic (Gen.iso19111.model.GeographicCRS.demote_to_2d (α := α) crs db) | other => other
  let mut coordinate_system := self.coordinate_system
  coordinate_system := ({ coordinate_system with axes := Rs.slice coordinate_system.axes 0 (2 : Int) } : (Gen.iso19111.model.CartesianCS α))
  return ({ identified := (Gen.iso19111.model.Identified.named (α := α)) (Gen.iso19111.model.ProjectedCRS.name (α := α) self), base := base, conversion := self.conversion, coordinate_system := coordinate_system, implicit_cs := self.implicit_cs } : (Gen.iso19111.model.ProjectedCRS α))

def Gen.iso19111.model.DerivedProjectedCRS.demote_to_2d {α : Type} [Num α] (self : (Gen.iso19111.model.DerivedProjectedCRS α)) (db : (Option (Gen.iso19111.factory.DatabaseContext α))) : (Gen.iso19111.model.DerivedProjectedCRS α) := Id.run do
  let Gen.iso19111.model.CoordinateSystem.Cartesian cs := self.coordinate_system
    | return self
  if (Int.ofNat cs.axes.size) ≠ (3 : Int) then
    return self
  let mut coordinate_system := cs
  coordinate_system := ({ coordinate_system with axes := Rs.slice coordinate_system.axes 0 (2 : Int) } : (Gen.iso19111.model.CartesianCS α))
  return ({ identified := (Gen.iso19111.model.Identified.named (α := α)) (Gen.iso19111.model.DerivedProjectedCRS.name (α := α) self), base := Gen.iso19111.model.ProjectedCRS.demote_to_2d (α := α) self.base db, conversion := self.conversion, coordinate_system := Gen.iso19111.model.CoordinateSystem.Cartesian coordinate_system } : (Gen.iso19111.model.DerivedProjectedCRS α))

def Gen.iso19111.model.lax_geographic_pair {α : Type} [Num α] (first : (Gen.iso19111.model.Crs α)) (second : (Gen.iso19111.model.Crs α)) (db : (Option (Gen.iso19111.factory.DatabaseContext α))) : (Except Gen.iso19111.model.FactoryError (Option (Gen.iso19111.model.Crs α))) := do
  let some second_geographic := match second with | Gen.iso19111.model.Crs.Geographic second_geographic | Gen.iso19111.model.Crs.Geodetic (Gen.iso19111.model.GeodeticCRS.Geographic second_geographic) => some second_geographic | _ => none
    | return none
  let horizontal_source := match first with | Gen.iso19111.model.Crs.Bound bound => Gen.iso19111.model.BoundCRS.source_crs (α := α) bound | other => other
  let mut t'1 : (Option (Gen.iso19111.model.GeographicCRS α)) := default
  match horizontal_source with
  | Gen.iso19111.model.Crs.Geographic geographic | Gen.iso19111.model.Crs.Geodetic (Gen.iso19111.model.GeodeticCRS.Geographic geographic) =>
    t'1 := some geographic
  | Gen.iso19111.model.Crs.Projected projected =>
    match Gen.iso19111.model.ProjectedCRS.base_crs (α := α) projected with
    | Gen.iso19111.model.GeodeticCRS.Geographic geographic =>
      t'1 := some geographic
    | _ =>
      t'1 := none
  | _ =>
    return none
  let horizontal := t'1
  let demoted := Gen.iso19111.model.GeographicCRS.demote_to_2d (α := α) second_geographic db
  let equivalent := (Option.map (fun (horizontal'7 : (Gen.iso19111.model.GeographicCRS α)) => Gen.iso19111.model.GeographicCRS.is_equivalent_to_with (α := α) horizontal'7 demoted Gen.iso19111.equiv.Equivalence.Equivalent) horizontal).getD false
  if ¬ (equivalent = true) then
    throw (Gen.iso19111.model.FactoryError.Invalid "The 'vertical' geographic CRS is not equivalent to the geographic CRS of the horizontal part")
  let mut promoted := Gen.iso19111.model.Crs.promote_to_3d (α := α) first db
  let t'9 := Gen.iso19111.model.set_non_conformant_wkt1 (α := α) promoted
  promoted := t'9
  return some promoted

def Gen.iso19111.model.CompoundCRS.create_lax_with_database {α : Type} [Num α] (name : String) (components : (Array (Gen.iso19111.model.Crs α))) (db : (Option (Gen.iso19111.factory.DatabaseContext α))) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.Crs α)) := do
  let t'1 := components
  let part__2 := t'1
  if ((part__2.size = 2)) then
    let horizontal := Rs.idx part__2 0
    let second := Rs.idx part__2 1
    let t'3 ← (Gen.iso19111.model.lax_geographic_pair (α := α)) horizontal second db
    match t'3 with
    | some crs =>
      return crs
    | _ =>
      pure ()
  else
    match t'1 with
    | _ =>
      pure ()
  let t'5 := components
  let part__6 := t'5
  if ((part__6.size = 2) ∧ ((match Rs.idx part__6 1 with | Gen.iso19111.model.Crs.Vertical vertical => true | _ => false) = true)) then
    let horizontal := Rs.idx part__6 0
    let (vertical) := (match Rs.idx part__6 1 with | Gen.iso19111.model.Crs.Vertical vertical => (vertical) | _ => default : (Gen.iso19111.model.VerticalCRS α))
    if ((Option.map (fun (datum : (Gen.iso19111.model.VerticalReferenceFrame α)) => decide (datum.wkt1_type = "2002")) vertical.datum).getD false) = true then
      match horizontal with
      | Gen.iso19111.model.Crs.Geographic geographic =>
        if (Int.ofNat geographic.coordinate_system.axes.size) = (2 : Int) then
          return Gen.iso19111.model.Crs.Geographic ((Gen.iso19111.model.ellipsoidal_height_geographic (α := α)) geographic vertical)
      | _ =>
        pure ()
      match horizontal with
      | Gen.iso19111.model.Crs.Bound bound =>
        match Gen.iso19111.model.BoundCRS.source_crs (α := α) bound with
        | Gen.iso19111.model.Crs.Geographic geographic =>
          if (Int.ofNat geographic.coordinate_system.axes.size) = (2 : Int) then
            let mut promoted := bound
            promoted := ({ promoted with source := Gen.iso19111.model.Crs.Geographic ((Gen.iso19111.model.ellipsoidal_height_geographic (α := α)) geographic vertical) } : (Gen.iso19111.model.BoundCRS α))
            return Gen.iso19111.model.Crs.Bound promoted
        | _ =>
          pure ()
      | _ =>
        pure ()
  else
    match t'5 with
    | _ =>
      pure ()
  let t'14 ← (Gen.iso19111.model.CompoundCRS.create (α := α)) name components
  return Gen.iso19111.model.Crs.Compound t'14

def Gen.iso19111.model.CompoundCRS.create_lax {α : Type} [Num α] (name : String) (components : (Array (Gen.iso19111.model.Crs α))) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.Crs α)) :=
  (Gen.iso19111.model.CompoundCRS.create_lax_with_database (α := α)) name components none

def Gen.iso19111.model.Crs.non_deprecated {α : Type} [Num α] (self : (Gen.iso19111.model.Crs α)) (db : (Gen.iso19111.factory.DatabaseContext α)) : (Except Gen.iso19111.model.FactoryError (Array (Gen.iso19111.model.Crs α))) := do
  let mut t'1 : String := default
  match self with
  | Gen.iso19111.model.Crs.Geographic _ | Gen.iso19111.model.Crs.Geodetic _ =>
    t'1 := "geodetic_crs"
  | Gen.iso19111.model.Crs.Projected _ =>
    t'1 := "projected_crs"
  | Gen.iso19111.model.Crs.Vertical _ =>
    t'1 := "vertical_crs"
  | Gen.iso19111.model.Crs.Compound _ =>
    t'1 := "compound_crs"
  | Gen.iso19111.model.Crs.Bound _ | Gen.iso19111.model.Crs.Engineering _ | Gen.iso19111.model.Crs.DerivedProjected _ | Gen.iso19111.model.Crs.Temporal _ | Gen.iso19111.model.Crs.Parametric _ | Gen.iso19111.model.Crs.Derived _ =>
    return #[]
  let table := t'1
  let some identifier := Rs.getO (Gen.iso19111.model.Crs.identifiers (α := α) self) 0
    | return #[]
  let t'8 ← Gen.iso19111.factory.DatabaseContext.non_deprecated_codes (α := α) db table (Gen.iso19111.model.Identifier.code_space' (α := α) identifier) (Gen.iso19111.model.Identifier.code' (α := α) identifier)
  let pairs := t'8
  let mut replacements : (Array (Gen.iso19111.model.Crs α)) := #[]
  for (authority, code) in pairs do
    let factory := (Gen.iso19111.factory.AuthorityFactory.create (α := α)) db authority
    let t'9 ← Gen.iso19111.factory.AuthorityFactory.create_coordinate_reference_system (α := α) factory code
    replacements := replacements.push t'9
  return replacements

end ProjModel
