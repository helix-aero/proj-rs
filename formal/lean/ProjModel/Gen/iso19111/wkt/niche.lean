-- Written by formal/extract from src/iso19111/wkt/niche.rs. Do not edit.
import ProjModel.Text
import ProjModel.Gen.iso19111.niche

set_option linter.unusedVariables false
set_option maxRecDepth 100000

namespace ProjModel

namespace Gen.iso19111.wkt.niche

def derived_wkt_refusal {α : Type} [Num α] (kind : Gen.iso19111.niche.DerivedKind) : String :=
  (match kind with | Gen.iso19111.niche.DerivedKind.Geographic => "DerivedGeographicCRS can only be exported to WKT2" | Gen.iso19111.niche.DerivedKind.Geodetic => "DerivedGeodeticCRS can only be exported to WKT2" | Gen.iso19111.niche.DerivedKind.Vertical => "DerivedVerticalCRS can only be exported to WKT2" | Gen.iso19111.niche.DerivedKind.Engineering => "DerivedEngineeringCRS can only be exported to WKT2:2019" | Gen.iso19111.niche.DerivedKind.Parametric => "DerivedParametricCRS can only be exported to WKT2" | Gen.iso19111.niche.DerivedKind.Temporal => "DerivedTemporalCRS can only be exported to WKT2")

def is_iso_8601 {α : Type} [Num α] (text : String) : Bool :=
  (Option.map (fun (ch : Char) => Rs.isDigit (Rs.cp ch)) (Rs.getO (Rs.chars text) 0)).getD false

end Gen.iso19111.wkt.niche

end ProjModel
