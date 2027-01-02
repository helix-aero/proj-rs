-- Written by formal/extract from src/iso19111/wkt/niche.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.iso19111.model.s01

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.iso19111.wkt.niche.geodetic_parts {α : Type} [Num α] (crs : (Gen.iso19111.model.Crs α)) : (Option ((Option (Gen.iso19111.model.GeodeticReferenceFrame α)) × (Option (Gen.iso19111.model.DatumEnsemble α)) × Bool)) :=
  match crs with | Gen.iso19111.model.Crs.Geographic base => some (base.datum, base.ensemble, true) | Gen.iso19111.model.Crs.Geodetic base => some (Gen.iso19111.model.GeodeticCRS.datum (α := α) base, Gen.iso19111.model.GeodeticCRS.datum_ensemble (α := α) base, match base with | Gen.iso19111.model.GeodeticCRS.Geographic _ => true | _ => false) | _ => none

end ProjModel
