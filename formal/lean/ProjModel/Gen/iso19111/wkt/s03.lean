-- Written by formal/extract from src/iso19111/wkt.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.iso19111.model.s00
import ProjModel.Gen.iso19111.model.s01
import ProjModel.Gen.iso19111.model.s02

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.iso19111.wkt.omitted_zero_parameter {α : Type} [Num α] (conversion : (Gen.iso19111.model.Conversion α)) (parameter : (Gen.iso19111.model.Parameter α)) : Bool :=
  (let zero := match parameter.value with | Gen.iso19111.model.ParameterValue.Measure measure => (if (Num.eq (Gen.iso19111.model.Measure.si_value (α := α) measure) (0.0 : α)) then true else (match parameter.value with | _ => false)) | _ => (match parameter.value with | _ => false); match (Gen.iso19111.model.OperationMethod.epsg_text (α := α) conversion.method, parameter.code) with | ("1028", "8801") | ("1029", "8801") => zero | ("9838", "8806") | ("9838", "8807") => zero | _ => false)

@[nospecialize] def Gen.iso19111.wkt.loses_authalic_sphere {α : Type} [Num α] (crs : (Gen.iso19111.model.ProjectedCRS α)) : Bool :=
  (let method := Gen.iso19111.model.Conversion.method' (α := α) crs.conversion; (decide ((Gen.iso19111.model.OperationMethod.epsg_number (α := α) method) = (1027 : Int))) && ((Option.map (fun (ellipsoid : (Gen.iso19111.model.Ellipsoid α)) => !(Gen.iso19111.model.Ellipsoid.is_sphere (α := α) ellipsoid)) (Gen.iso19111.model.GeodeticCRS.ellipsoid (α := α) (Gen.iso19111.model.ProjectedCRS.base_crs (α := α) crs))).getD false))

end ProjModel
