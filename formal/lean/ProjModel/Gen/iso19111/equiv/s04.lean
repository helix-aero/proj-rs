-- Written by formal/extract from src/iso19111/equiv.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.iso19111.equiv.s00
import ProjModel.Gen.iso19111.equiv.s02
import ProjModel.Gen.iso19111.factory.s03
import ProjModel.Gen.iso19111.model.s00
import ProjModel.Gen.iso19111.model.s01

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.iso19111.equiv.alias_names_equivalent {α : Type} [Num α] (this_name : String) (other_name : String) (db : (Gen.iso19111.factory.DatabaseContext α)) : Bool :=
  (Gen.iso19111.factory.DatabaseContext.get_aliases (α := α) db "" "" this_name "geodetic_datum" "").any (fun (alias : String) => (Gen.iso19111.equiv.equivalent_name_bigger_differences (α := α)) other_name alias)

@[nospecialize] def Gen.iso19111.equiv.names_equivalent_by_identifier {α : Type} [Num α] (frame : (Gen.iso19111.model.GeodeticReferenceFrame α)) (this_name : String) (other_name : String) (db : (Gen.iso19111.factory.DatabaseContext α)) : Bool := Id.run do
  let some identifier := Rs.getO (Gen.iso19111.model.GeodeticReferenceFrame.identifiers (α := α) frame) 0
    | return false
  let official := Gen.iso19111.factory.DatabaseContext.object_name (α := α) db "geodetic_datum" (Gen.iso19111.model.Identifier.code_space' (α := α) identifier) (Gen.iso19111.model.Identifier.code' (α := α) identifier)
  let aliases := Gen.iso19111.factory.DatabaseContext.get_aliases (α := α) db (Gen.iso19111.model.Identifier.code_space' (α := α) identifier) (Gen.iso19111.model.Identifier.code' (α := α) identifier) this_name "geodetic_datum" ""
  let matches' := fun (name : String) => ((Gen.iso19111.equiv.equivalent_name_bigger_differences (α := α)) name official) || (aliases.any (fun (alias : String) => (Gen.iso19111.equiv.equivalent_name_bigger_differences (α := α)) name alias))
  return (matches' this_name) && (matches' other_name)

@[nospecialize] def Gen.iso19111.equiv.frame_names_equivalent_by_db {α : Type} [Num α] (this : (Gen.iso19111.model.GeodeticReferenceFrame α)) (other : (Gen.iso19111.model.GeodeticReferenceFrame α)) (db : (Gen.iso19111.factory.DatabaseContext α)) : Bool :=
  (let compare := (fun (this_name : String) (other_name : String) => (Id.run do
          if ((this_name = other_name) ∨ (this_name = "unknown")) ∨ (other_name = "unknown") then
            return true
          if (((Gen.iso19111.equiv.starts_with_ci (α := α)) this_name "Unknown based on ") = true) ∨ (((Gen.iso19111.equiv.starts_with_ci (α := α)) other_name "Unknown based on ") = true) then
            return false
          return ((((!(Gen.iso19111.model.GeodeticReferenceFrame.identifiers (α := α) this).isEmpty) && ((Gen.iso19111.equiv.names_equivalent_by_identifier (α := α)) this this_name other_name db)) || ((!(Gen.iso19111.model.GeodeticReferenceFrame.identifiers (α := α) other).isEmpty) && ((Gen.iso19111.equiv.names_equivalent_by_identifier (α := α)) other other_name this_name db))) || ((Gen.iso19111.equiv.alias_names_equivalent (α := α)) this_name other_name db)) || ((Gen.iso19111.equiv.alias_names_equivalent (α := α)) other_name this_name db))); let this_prefixed := (Gen.iso19111.equiv.starts_with_ci (α := α)) (Gen.iso19111.model.GeodeticReferenceFrame.name (α := α) this) "D_"; let other_prefixed := (Gen.iso19111.equiv.starts_with_ci (α := α)) (Gen.iso19111.model.GeodeticReferenceFrame.name (α := α) other) "D_"; if (this_prefixed = true) ∧ (¬ (other_prefixed = true)) then (let stripped := Rs.sliceStr (Gen.iso19111.model.GeodeticReferenceFrame.name (α := α) this) (2 : Int) (Rs.slen (Gen.iso19111.model.GeodeticReferenceFrame.name (α := α) this)); ((Gen.iso19111.equiv.equivalent_name_bigger_differences (α := α)) stripped (Gen.iso19111.model.GeodeticReferenceFrame.name (α := α) other)) || (compare stripped (Gen.iso19111.model.GeodeticReferenceFrame.name (α := α) other))) else (if (¬ (this_prefixed = true)) ∧ (other_prefixed = true) then (let stripped := Rs.sliceStr (Gen.iso19111.model.GeodeticReferenceFrame.name (α := α) other) (2 : Int) (Rs.slen (Gen.iso19111.model.GeodeticReferenceFrame.name (α := α) other)); ((Gen.iso19111.equiv.equivalent_name_bigger_differences (α := α)) (Gen.iso19111.model.GeodeticReferenceFrame.name (α := α) this) stripped) || (compare (Gen.iso19111.model.GeodeticReferenceFrame.name (α := α) this) stripped)) else (compare (Gen.iso19111.model.GeodeticReferenceFrame.name (α := α) this) (Gen.iso19111.model.GeodeticReferenceFrame.name (α := α) other))))

@[nospecialize] def Gen.iso19111.equiv.frames_equivalent_with_database {α : Type} [Num α] (left : (Gen.iso19111.model.GeodeticReferenceFrame α)) (right : (Gen.iso19111.model.GeodeticReferenceFrame α)) (db : (Gen.iso19111.factory.DatabaseContext α)) : Bool :=
  ((((((Gen.iso19111.equiv.equivalent_name (α := α)) (Gen.iso19111.model.GeodeticReferenceFrame.name (α := α) left) (Gen.iso19111.model.GeodeticReferenceFrame.name (α := α) right)) || ((Gen.iso19111.equiv.frame_names_equivalent_by_db (α := α)) left right db)) && ((Gen.iso19111.equiv.ellipsoid_equivalent_criterion (α := α)) (Gen.iso19111.model.GeodeticReferenceFrame.ellipsoid' (α := α) left) (Gen.iso19111.model.GeodeticReferenceFrame.ellipsoid' (α := α) right) Gen.iso19111.equiv.Equivalence.Equivalent)) && ((Gen.iso19111.equiv.meridian_equivalent_criterion (α := α)) (Gen.iso19111.model.GeodeticReferenceFrame.prime_meridian' (α := α) left) (Gen.iso19111.model.GeodeticReferenceFrame.prime_meridian' (α := α) right) Gen.iso19111.equiv.Equivalence.Equivalent)) && ((Gen.iso19111.equiv.epoch_equivalent (α := α)) (Gen.iso19111.model.GeodeticReferenceFrame.frame_reference_epoch (α := α) left) (Gen.iso19111.model.GeodeticReferenceFrame.frame_reference_epoch (α := α) right) Gen.iso19111.equiv.Equivalence.Equivalent)) && ((Gen.iso19111.equiv.models_equivalent (α := α)) ((Gen.iso19111.equiv.geodetic_motion (α := α)) left) ((Gen.iso19111.equiv.geodetic_motion (α := α)) right))

@[nospecialize] def Gen.iso19111.equiv.same_geodetic_datum_with_database {α : Type} [Num α] (left : (Gen.iso19111.model.Crs α)) (right : (Gen.iso19111.model.Crs α)) (db : (Gen.iso19111.factory.DatabaseContext α)) : Bool := Id.run do
  let (some left'1, some right'2) := ((Gen.iso19111.equiv.geodetic_frame (α := α)) left, (Gen.iso19111.equiv.geodetic_frame (α := α)) right)
    | return false
  return (decide ((decide (left'1.identified.name = "unknown")) = (decide (right'2.identified.name = "unknown")))) && ((Gen.iso19111.equiv.frames_equivalent_with_database (α := α)) left'1 right'2 db)

end ProjModel
