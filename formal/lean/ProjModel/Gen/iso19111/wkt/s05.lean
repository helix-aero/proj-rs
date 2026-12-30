-- Written by formal/extract from src/iso19111/wkt.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.iso19111.esri_parammap.s02
import ProjModel.Gen.iso19111.esri_parammap.s04
import ProjModel.Gen.iso19111.model.s00
import ProjModel.Gen.iso19111.model.s01
import ProjModel.Gen.iso19111.model.s02
import ProjModel.Gen.iso19111.parammap.s01
import ProjModel.Gen.iso19111.wkt.s00
import ProjModel.Gen.iso19111.wkt.s01
import ProjModel.Gen.iso19111.wkt.s02
import ProjModel.Gen.iso19111.wkt.s03
import ProjModel.Gen.iso19111.wkt.s04

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

set_option genInjectivity false in
set_option genSizeOf false in
structure Gen.iso19111.wkt.export_conversion.Cycle (α : Type) [Num α] where
  iso19111_wkt_export_conversion : ∀ (conversion : (Gen.iso19111.model.Conversion α)) (formatter : (Gen.iso19111.wkt.WktFormatter α)) (base_shape : Gen.iso19111.wkt.BaseShape) (owner : (Option (Gen.iso19111.wkt.OwnerCrs α))), (Except Gen.iso19111.model.FactoryError (Gen.iso19111.wkt.WktFormatter α))
  iso19111_wkt_export_conversion_wkt1 : ∀ (conversion : (Gen.iso19111.model.Conversion α)) (formatter : (Gen.iso19111.wkt.WktFormatter α)) (base_shape : Gen.iso19111.wkt.BaseShape) (owner : (Option (Gen.iso19111.wkt.OwnerCrs α))), (Except Gen.iso19111.model.FactoryError (Gen.iso19111.wkt.WktFormatter α))

@[nospecialize] def Gen.iso19111.wkt.export_conversion.once {α : Type} [Num α] (rec' : Unit → Gen.iso19111.wkt.export_conversion.Cycle α) (conversion : (Gen.iso19111.model.Conversion α)) (formatter : (Gen.iso19111.wkt.WktFormatter α)) (base_shape : Gen.iso19111.wkt.BaseShape) (owner : (Option (Gen.iso19111.wkt.OwnerCrs α))) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.wkt.WktFormatter α)) := do
  let mut formatter := formatter
  if (¬ (formatter.wkt2 = true)) ∧ ((Rs.startsWith (Gen.iso19111.model.OperationMethod.name' (α := α) (Gen.iso19111.model.Conversion.method' (α := α) conversion)) (Rs.pStr "PROJ-based operation method")) = true) then
    throw (Gen.iso19111.model.FactoryError.Format "PROJBasedOperation can only be exported to WKT2")
  if (¬ (formatter.wkt2 = true)) ∧ (formatter.esri = true) then
    let t'2 ← (rec' ()).iso19111_wkt_export_conversion_wkt1 conversion formatter base_shape owner
    formatter := t'2
    return formatter
  if formatter.wkt2 = true then
    let t'4 := Gen.iso19111.wkt.WktFormatter.start_node (α := α) formatter (if formatter.use_deriving_conversion = true then "DERIVINGCONVERSION" else "CONVERSION") ((Gen.iso19111.wkt.node_from_ids (α := α)) conversion.identified.identifiers)
    formatter := t'4
    let t'6 := Gen.iso19111.wkt.WktFormatter.add_quoted (α := α) formatter (Gen.iso19111.model.Conversion.name (α := α) conversion)
    formatter := t'6
    let mut inverse_method : (Gen.iso19111.model.OperationMethod α) := default
    let mut t'7 : (Gen.iso19111.model.OperationMethod α) := default
    if conversion.inverted = true then
      inverse_method := (Gen.iso19111.wkt.inverted_method (α := α)) conversion.method
      t'7 := inverse_method
    else
      t'7 := conversion.method
    let method := t'7
    let t'9 ← Gen.iso19111.wkt.export_method (α := α) method formatter
    formatter := t'9
    for parameter in conversion.parameters do
      if ((Gen.iso19111.wkt.omitted_zero_parameter (α := α)) conversion parameter) = true then
        continue
      let t'11 ← Gen.iso19111.wkt.export_parameter (α := α) parameter formatter
      formatter := t'11
    let t'13 ← Gen.iso19111.wkt.export_interpolation_code (α := α) conversion formatter
    formatter := t'13
    let t'15 := Gen.iso19111.wkt.WktFormatter.format_ids (α := α) formatter conversion.identified.identifiers
    formatter := t'15
    let t'17 := Gen.iso19111.wkt.WktFormatter.end_node (α := α) formatter
    formatter := t'17
    return formatter
  let t'20 := (rec' ()).iso19111_wkt_export_conversion_wkt1 conversion formatter base_shape owner
  match t'20 with
  | .ok t'19 =>
    formatter := t'19
  | .error _ => pure ()
  Except.map (fun _ => ()) t'20
  return formatter

@[nospecialize] def Gen.iso19111.wkt.export_conversion_wkt1.once {α : Type} [Num α] (rec' : Unit → Gen.iso19111.wkt.export_conversion.Cycle α) (conversion : (Gen.iso19111.model.Conversion α)) (formatter : (Gen.iso19111.wkt.WktFormatter α)) (base_shape : Gen.iso19111.wkt.BaseShape) (owner : (Option (Gen.iso19111.wkt.OwnerCrs α))) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.wkt.WktFormatter α)) := do
  let mut formatter := formatter
  if formatter.esri = true then
    let squared := owner.bind (fun (owner'1 : (Gen.iso19111.wkt.OwnerCrs α)) => owner'1.squared_eccentricity)
    let t'2 ← (Gen.iso19111.esri_parammap.mercator_variant_b (α := α)) conversion squared
    match t'2 with
    | some variant_b =>
      let t'5 := (rec' ()).iso19111_wkt_export_conversion variant_b formatter base_shape owner
      match t'5 with
      | .ok t'4 =>
        formatter := t'4
      | .error _ => pure ()
      Except.map (fun _ => ()) t'5
      return formatter
    | _ =>
      pure ()
  formatter := ({ formatter with output_unit := formatter.output_unit.push false } : (Gen.iso19111.wkt.WktFormatter α))
  formatter := ({ formatter with output_id := formatter.output_id.push false } : (Gen.iso19111.wkt.WktFormatter α))
  if formatter.esri = true then
    let sphere := (decide (base_shape = Gen.iso19111.wkt.BaseShape.Sphere)) && (decide ((Gen.iso19111.model.OperationMethod.epsg_text (α := α) conversion.method) = "1026"))
    let code := (Rs.parseInt (-(2 ^ 31)) (2 ^ 31 - 1) (Gen.iso19111.model.OperationMethod.epsg_text (α := α) conversion.method)).toOption.getD (0 : Int)
    let (name, code'6) := if sphere = true then ("Mercator (variant A)", (9804 : Int)) else (Gen.iso19111.model.OperationMethod.name' (α := α) conversion.method, code)
    match (Gen.iso19111.esri_parammap.esri_method (α := α)) conversion name code'6 (Option.map (fun (owner'7 : (Gen.iso19111.wkt.OwnerCrs α)) => owner'7.name) owner) with
    | some choice =>
      let t'9 := Gen.iso19111.wkt.export_esri_method (α := α) conversion choice formatter
      formatter := t'9
      let t'10 := formatter.output_id.back?
      formatter := ({ formatter with output_id := formatter.output_id.pop } : (Gen.iso19111.wkt.WktFormatter α))
      let t'11 := formatter.output_unit.back?
      formatter := ({ formatter with output_unit := formatter.output_unit.pop } : (Gen.iso19111.wkt.WktFormatter α))
      return formatter
    | _ =>
      pure ()
  if (Gen.iso19111.model.OperationMethod.epsg_text (α := α) conversion.method) = "1024" then
    let t'13 := Gen.iso19111.wkt.WktFormatter.start_node (α := α) formatter "PROJECTION" Gen.iso19111.wkt.NodeId.Absent
    formatter := t'13
    let t'15 := Gen.iso19111.wkt.WktFormatter.add_quoted (α := α) formatter "Mercator_1SP"
    formatter := t'15
    let t'17 := Gen.iso19111.wkt.WktFormatter.end_node (α := α) formatter
    formatter := t'17
    let t'18 ← (Gen.iso19111.wkt.parameter_number (α := α)) conversion "8802"
    let t'20 ← Gen.iso19111.wkt.write_wkt1_parameter (α := α) formatter "central_meridian" t'18
    formatter := t'20
    let t'22 := Gen.iso19111.wkt.WktFormatter.start_node (α := α) formatter "PARAMETER" Gen.iso19111.wkt.NodeId.Absent
    formatter := t'22
    let t'24 := Gen.iso19111.wkt.WktFormatter.add_quoted (α := α) formatter "scale_factor"
    formatter := t'24
    let t'26 := Gen.iso19111.wkt.WktFormatter.add_number (α := α) formatter (1.0 : α)
    formatter := t'26
    let t'28 := Gen.iso19111.wkt.WktFormatter.end_node (α := α) formatter
    formatter := t'28
    let t'29 ← (Gen.iso19111.wkt.parameter_number (α := α)) conversion "8806"
    let t'31 ← Gen.iso19111.wkt.write_wkt1_parameter (α := α) formatter "false_easting" t'29
    formatter := t'31
    let t'32 ← (Gen.iso19111.wkt.parameter_number (α := α)) conversion "8807"
    let t'34 ← Gen.iso19111.wkt.write_wkt1_parameter (α := α) formatter "false_northing" t'32
    formatter := t'34
  else
    if ((Gen.iso19111.model.OperationMethod.epsg_text (α := α) conversion.method) = "9804") ∨ ((base_shape = Gen.iso19111.wkt.BaseShape.Sphere) ∧ ((Gen.iso19111.model.OperationMethod.epsg_text (α := α) conversion.method) = "1026")) then
      let latitude := ((Gen.iso19111.wkt.parameter_number (α := α)) conversion "8801").toOption.getD (0.0 : α)
      if ¬ Num.eq latitude (0.0 : α) then
        throw (Gen.iso19111.model.FactoryError.Format "Unsupported value for Latitude of natural origin")
    if ((¬ (formatter.esri = true)) ∧ (base_shape = Gen.iso19111.wkt.BaseShape.Sphere)) ∧ ((Gen.iso19111.model.OperationMethod.epsg_text (α := α) conversion.method) = "1026") then
      let t'36 := Gen.iso19111.wkt.WktFormatter.start_node (α := α) formatter "PROJECTION" Gen.iso19111.wkt.NodeId.Absent
      formatter := t'36
      let t'38 := Gen.iso19111.wkt.WktFormatter.add_quoted (α := α) formatter "Mercator_1SP"
      formatter := t'38
      let t'40 := Gen.iso19111.wkt.WktFormatter.end_node (α := α) formatter
      formatter := t'40
      let mercator_a := (Gen.iso19111.parammap.method_by_code (α := α)) (9804 : Int)
      for parameter in conversion.parameters do
        if parameter.code = "8801" then
          continue
        let some name := (Gen.iso19111.wkt.wkt1_parameter_name (α := α)) mercator_a parameter
          | continue
        let t'42 := Gen.iso19111.wkt.WktFormatter.start_node (α := α) formatter "PARAMETER" Gen.iso19111.wkt.NodeId.Absent
        formatter := t'42
        let t'44 := Gen.iso19111.wkt.WktFormatter.add_quoted (α := α) formatter name
        formatter := t'44
        let t'46 ← Gen.iso19111.wkt.add_parameter_value (α := α) parameter formatter
        formatter := t'46
        let t'48 := Gen.iso19111.wkt.WktFormatter.end_node (α := α) formatter
        formatter := t'48
      let t'49 := formatter.output_id.back?
      formatter := ({ formatter with output_id := formatter.output_id.pop } : (Gen.iso19111.wkt.WktFormatter α))
      let t'50 := formatter.output_unit.back?
      formatter := ({ formatter with output_unit := formatter.output_unit.pop } : (Gen.iso19111.wkt.WktFormatter α))
      return formatter
    let t'52 := Gen.iso19111.wkt.WktFormatter.start_node (α := α) formatter "PROJECTION" Gen.iso19111.wkt.NodeId.Absent
    formatter := t'52
    let t'53 ← (Gen.iso19111.wkt.wkt1_method_name (α := α)) conversion.method
    let t'55 := Gen.iso19111.wkt.WktFormatter.add_quoted (α := α) formatter t'53
    formatter := t'55
    let t'57 := Gen.iso19111.wkt.WktFormatter.end_node (α := α) formatter
    formatter := t'57
    if (Rs.startsWith conversion.method.name (Rs.pStr "PROJ ")) = true then
      let t'58 := formatter.output_id.back?
      formatter := ({ formatter with output_id := formatter.output_id.pop } : (Gen.iso19111.wkt.WktFormatter α))
      let t'59 := formatter.output_unit.back?
      formatter := ({ formatter with output_unit := formatter.output_unit.pop } : (Gen.iso19111.wkt.WktFormatter α))
      return formatter
    let mapped := (Gen.iso19111.wkt.lookup_method (α := α)) conversion.method
    for parameter in conversion.parameters do
      if ((Gen.iso19111.wkt.omitted_zero_parameter (α := α)) conversion parameter) = true then
        continue
      let name := if formatter.esri = true then (some parameter.name) else ((Gen.iso19111.wkt.wkt1_parameter_name (α := α)) mapped parameter)
      let some name'60 := name
        | continue
      let t'62 := Gen.iso19111.wkt.WktFormatter.start_node (α := α) formatter "PARAMETER" Gen.iso19111.wkt.NodeId.Absent
      formatter := t'62
      let t'64 := Gen.iso19111.wkt.WktFormatter.add_quoted (α := α) formatter name'60
      formatter := t'64
      let t'66 ← Gen.iso19111.wkt.add_parameter_value (α := α) parameter formatter
      formatter := t'66
      let t'68 := Gen.iso19111.wkt.WktFormatter.end_node (α := α) formatter
      formatter := t'68
    if ((¬ (formatter.esri = true)) ∧ ((match Gen.iso19111.model.OperationMethod.epsg_text (α := α) conversion.method with | "9812" | "9815" => true | _ => false) = true)) ∧ (¬ ((conversion.parameters.any (fun (parameter : (Gen.iso19111.model.Parameter α)) => decide (parameter.code = "8814"))) = true)) then
      match conversion.parameters.find? (fun (p : (Gen.iso19111.model.Parameter α)) => decide (p.code = "8813")) with
      | some azimuth =>
        let t'70 := Gen.iso19111.wkt.WktFormatter.start_node (α := α) formatter "PARAMETER" Gen.iso19111.wkt.NodeId.Absent
        formatter := t'70
        let t'72 := Gen.iso19111.wkt.WktFormatter.add_quoted (α := α) formatter "rectified_grid_angle"
        formatter := t'72
        let t'74 ← Gen.iso19111.wkt.add_parameter_value (α := α) azimuth formatter
        formatter := t'74
        let t'76 := Gen.iso19111.wkt.WktFormatter.end_node (α := α) formatter
        formatter := t'76
      | _ =>
        pure ()
  let t'77 := formatter.output_id.back?
  formatter := ({ formatter with output_id := formatter.output_id.pop } : (Gen.iso19111.wkt.WktFormatter α))
  let t'78 := formatter.output_unit.back?
  formatter := ({ formatter with output_unit := formatter.output_unit.pop } : (Gen.iso19111.wkt.WktFormatter α))
  return formatter

@[nospecialize] def Gen.iso19111.wkt.export_conversion.deep {α : Type} [Num α] (n : Nat) : Unit → Gen.iso19111.wkt.export_conversion.Cycle α :=
  match n with
  | 0 => fun _ => {
      iso19111_wkt_export_conversion := fun conversion formatter base_shape owner => default
      iso19111_wkt_export_conversion_wkt1 := fun conversion formatter base_shape owner => default
    }
  | n + 1 => fun _ => {
      iso19111_wkt_export_conversion := fun conversion formatter base_shape owner => Gen.iso19111.wkt.export_conversion.once (α := α) (Gen.iso19111.wkt.export_conversion.deep (α := α) n) conversion formatter base_shape owner
      iso19111_wkt_export_conversion_wkt1 := fun conversion formatter base_shape owner => Gen.iso19111.wkt.export_conversion_wkt1.once (α := α) (Gen.iso19111.wkt.export_conversion.deep (α := α) n) conversion formatter base_shape owner
    }

@[nospecialize] def Gen.iso19111.wkt.export_conversion {α : Type} [Num α] (conversion : (Gen.iso19111.model.Conversion α)) (formatter : (Gen.iso19111.wkt.WktFormatter α)) (base_shape : Gen.iso19111.wkt.BaseShape) (owner : (Option (Gen.iso19111.wkt.OwnerCrs α))) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.wkt.WktFormatter α)) :=
  Gen.iso19111.wkt.export_conversion.once (α := α) (Gen.iso19111.wkt.export_conversion.deep (α := α) Rs.loopFuel) conversion formatter base_shape owner

@[nospecialize] def Gen.iso19111.wkt.export_conversion_wkt1 {α : Type} [Num α] (conversion : (Gen.iso19111.model.Conversion α)) (formatter : (Gen.iso19111.wkt.WktFormatter α)) (base_shape : Gen.iso19111.wkt.BaseShape) (owner : (Option (Gen.iso19111.wkt.OwnerCrs α))) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.wkt.WktFormatter α)) :=
  Gen.iso19111.wkt.export_conversion_wkt1.once (α := α) (Gen.iso19111.wkt.export_conversion.deep (α := α) Rs.loopFuel) conversion formatter base_shape owner

end ProjModel
