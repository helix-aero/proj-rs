-- Written by formal/extract from src/iso19111/proj_crs.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.iso19111.bound_import.s01
import ProjModel.Gen.iso19111.model.s00
import ProjModel.Gen.iso19111.model.s01
import ProjModel.Gen.iso19111.proj_crs.s01
import ProjModel.Gen.iso19111.proj_crs.s02
import ProjModel.Gen.iso19111.projstring.s04

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.iso19111.proj_crs.geocentric_from_proj_string {α : Type} [Num α] (tokens : (Array (String × String))) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.Crs α)) := do
  let t'1 ← (Gen.iso19111.projstring.datum_from_proj (α := α)) tokens
  let datum := (Gen.iso19111.proj_crs.titled_datum (α := α)) t'1 tokens
  let t'2 ← (Gen.iso19111.bound_import.build_unit (α := α)) tokens "units" "to_meter"
  let unit := t'2
  return Gen.iso19111.model.Crs.Geodetic (Gen.iso19111.model.GeodeticCRS.Geocentric ({ identified := (Gen.iso19111.model.Identified.named (α := α)) ((Gen.iso19111.proj_crs.title_or_unknown (α := α)) tokens), datum := some datum, ensemble := none, coordinate_system := (Gen.iso19111.model.CartesianCS.create_geocentric (α := α)) unit } : (Gen.iso19111.model.GeocentricCRS α)))

end ProjModel
