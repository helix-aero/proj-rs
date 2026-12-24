-- Written by formal/extract from src/iso19111/wkt.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.crs.s15
import ProjModel.Gen.iso19111.equiv.s00
import ProjModel.Gen.iso19111.factory.s03
import ProjModel.Gen.iso19111.model.s00
import ProjModel.Gen.iso19111.model.s01
import ProjModel.Gen.iso19111.model.s03
import ProjModel.Gen.iso19111.model.s08
import ProjModel.Gen.iso19111.wkt.s04
import ProjModel.Gen.iso19111.wkt_import.s03
import ProjModel.Gen.iso19111.wkt_import.s04

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

def Gen.iso19111.wkt.horizontal_for_compound {α : Type} [Num α] (crs : (Gen.iso19111.model.GeographicCRS α)) (formatter : (Gen.iso19111.wkt.WktFormatter α)) : (Gen.iso19111.model.GeographicCRS α) := Id.run do
  match (formatter.db, Rs.getO (Gen.iso19111.model.GeographicCRS.identifiers (α := α) crs) 0) with
  | (some db, some identifier) =>
    match Gen.iso19111.factory.AuthorityFactory.create_geographic_2d_crs_from_name (α := α) ((Gen.iso19111.factory.AuthorityFactory.create (α := α)) db (Gen.iso19111.model.Identifier.code_space' (α := α) identifier)) (Gen.iso19111.model.GeographicCRS.name (α := α) crs) with
    | .ok (some found) =>
      if (Gen.iso19111.model.GeographicCRS.is_2d_part_of_3d (α := α) found crs) = true then
        return found
    | _ =>
      pure ()
  | _ =>
    pure ()
  let mut flat := crs
  flat := ({ flat with coordinate_system := ({ flat.coordinate_system with axes := Rs.slice flat.coordinate_system.axes 0 (2 : Int) } : (Gen.iso19111.model.EllipsoidalCS α)) } : (Gen.iso19111.model.GeographicCRS α))
  flat := ({ flat with identified := ({ flat.identified with identifiers := #[] } : (Gen.iso19111.model.Identified α)) } : (Gen.iso19111.model.GeographicCRS α))
  return flat

def Gen.iso19111.wkt.esri_projected_text {α : Type} [Num α] (crs : (Gen.iso19111.model.ProjectedCRS α)) (formatter : (Gen.iso19111.wkt.WktFormatter α)) : (Option String) := do
  if (¬ (formatter.esri = true)) ∨ (formatter.wkt2 = true) then
    return (← none)
  let t'1 ← formatter.db
  let db := t'1
  let mut t'2 : String := default
  let t'3 := Rs.getO (Gen.iso19111.model.ProjectedCRS.identifiers (α := α) crs) 0
  match t'3 with
  | some identifier =>
    if ((Gen.iso19111.model.Identifier.code_space' (α := α) identifier) = "ESRI") then
      t'2 := Gen.iso19111.model.Identifier.code' (α := α) identifier
    else
      match t'3 with
      | _ =>
        let t'6 ← (Gen.iso19111.wkt.esri_registered_name (α := α)) crs.identified formatter
        let t'7 ← Gen.iso19111.factory.DatabaseContext.single_esri_projected_code (α := α) db t'6
        t'2 := t'7
  | _ =>
    match t'3 with
    | _ =>
      let t'9 ← (Gen.iso19111.wkt.esri_registered_name (α := α)) crs.identified formatter
      let t'10 ← Gen.iso19111.factory.DatabaseContext.single_esri_projected_code (α := α) db t'9
      t'2 := t'10
  let code := t'2
  let t'11 ← Gen.iso19111.factory.DatabaseContext.text_definition (α := α) db "projected_crs" "ESRI" code
  let text := t'11
  if ¬ ((Rs.startsWith text (Rs.pStr "PROJCS")) = true) then
    return (← none)
  let mut parser := Gen.iso19111.wkt_import.WktParser.new (α := α)
  let (t'12, t'13) := Gen.iso19111.wkt_import.WktParser.attach_database (α := α) parser db
  parser := t'13
  let t'16 := Gen.iso19111.wkt_import.WktParser.create_from_wkt (α := α) parser text
  match t'16 with
  | .ok (t'14, t'15) =>
    parser := t'15
  | .error _ => pure ()
  let .ok object := Except.map (fun x => x.1) t'16
    | return (← none)
  let some (Gen.iso19111.model.Crs.Projected parsed) := Gen.iso19111.wkt_import.WktObject.crs (α := α) object
    | return (← none)
  if (Gen.iso19111.model.ProjectedCRS.is_equivalent_to_with (α := α) crs parsed Gen.iso19111.equiv.Equivalence.Equivalent) then some text else none

end ProjModel
