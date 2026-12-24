-- Written by formal/extract from src/iso19111/wkt_import.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.crs.s15
import ProjModel.Gen.iso19111.model.s00
import ProjModel.Gen.iso19111.model.s01
import ProjModel.Gen.iso19111.wkt_import.s00

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

def Gen.iso19111.wkt_import.WktParser.conversion_from_proj4_extension {α : Type} [Num α] (node : Gen.iso19111.wkt_import.WktNode) : (Except Gen.iso19111.model.FactoryError (Option (Gen.iso19111.model.Conversion α))) := do
  let some extension := Gen.iso19111.wkt_import.WktNode.child (α := α) node #["EXTENSION"]
    | return none
  if ((Int.ofNat extension.children.size) ≠ (2 : Int)) ∨ (¬ (((Gen.iso19111.wkt_import.ci_eq (α := α)) ((Gen.iso19111.wkt_import.strip_quotes (α := α)) (Rs.idx extension.children (0 : Int))) "PROJ4") = true)) then
    return none
  let mut proj := (Gen.iso19111.wkt_import.strip_quotes (α := α)) (Rs.idx extension.children (1 : Int))
  if (¬ ((Rs.startsWith proj (Rs.pStr "+proj=")) = true)) ∧ (¬ ((Rs.startsWith proj (Rs.pStr "proj=")) = true)) then
    return none
  if ¬ ((Rs.contains proj (Rs.pStr "type=crs")) = true) then
    proj := proj ++ " +type=crs"
  match (Gen.iso19111.projstring.create_crs_from_proj_string (α := α)) proj with
  | .ok (Gen.iso19111.model.Crs.Projected projected) =>
    return some (Gen.iso19111.model.ProjectedCRS.deriving_conversion (α := α) projected)
  | _ =>
    return none

end ProjModel
