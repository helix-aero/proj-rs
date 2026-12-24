-- Written by formal/extract from src/iso19111/wkt.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.iso19111.esri_parammap.s00
import ProjModel.Gen.iso19111.esri_parammap.s02
import ProjModel.Gen.iso19111.factory.s00
import ProjModel.Gen.iso19111.factory.s02
import ProjModel.Gen.iso19111.factory.s03
import ProjModel.Gen.iso19111.model.s00
import ProjModel.Gen.iso19111.model.s01
import ProjModel.Gen.iso19111.model.s03
import ProjModel.Gen.iso19111.niche.s00
import ProjModel.Gen.iso19111.niche.s02
import ProjModel.Gen.iso19111.wkt.s00
import ProjModel.Gen.iso19111.wkt.s01
import ProjModel.Gen.iso19111.wkt.s02
import ProjModel.Gen.iso19111.wkt_import.s00

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

structure Gen.iso19111.wkt.WktFormatter (α : Type) where
  convention : Gen.iso19111.wkt.WktConvention
  wkt2 : Bool
  keywords_2019 : Bool
  esri : Bool
  multi_line : Bool
  strict : Bool
  indent_width : Int
  id_on_top_only : Bool
  output_axis_order : Bool
  omit_greenwich : Bool
  omit_ellipsoid_metre : Bool
  omit_parameter_unit_if_axis : Bool
  force_unit_keyword : Bool
  cs_unit_once : Bool
  prime_meridian_degree : Bool
  output_axis : Gen.iso19111.wkt.OutputAxisRule
  allow_ellipsoidal_height : Bool
  allow_linunit : Bool
  towgs84 : (Option (Array α))
  vdatum_grid : (Option String)
  hdatum_grid : (Option String)
  compound_geog_name : (Option String)
  result : String
  indent_level : Int
  stack_has_child : (Array Bool)
  stack_has_id : (Array Bool)
  stack_empty : (Array Bool)
  output_id : (Array Bool)
  output_unit : (Array Bool)
  axis_linear : (Array (Gen.iso19111.model.UnitOfMeasure α))
  axis_angular : (Array (Gen.iso19111.model.UnitOfMeasure α))
  abridged : Bool
  use_deriving_conversion : Bool
  usage_disabled : Int
  db : (Option (Gen.iso19111.factory.DatabaseContext α))
deriving Inhabited

def Gen.iso19111.wkt.WktFormatter.start_child {α : Type} [Num α] (self : (Gen.iso19111.wkt.WktFormatter α)) : (Gen.iso19111.wkt.WktFormatter α) := Id.run do
  let mut self := self
  let t'2 := Int.ofNat self.stack_has_child.size - 1
  if 0 ≤ t'2 ∧ t'2 < Int.ofNat self.stack_has_child.size then
    let t'5 := t'2
    if (Rs.idx self.stack_has_child t'5) = true then
      self := ({ self with result := self.result.push ',' } : (Gen.iso19111.wkt.WktFormatter α))
    self := ({ self with stack_has_child := Rs.setIdx self.stack_has_child t'5 true } : (Gen.iso19111.wkt.WktFormatter α))
  return self

def Gen.iso19111.wkt.WktFormatter.add_quoted {α : Type} [Num α] (self : (Gen.iso19111.wkt.WktFormatter α)) (text : String) : (Gen.iso19111.wkt.WktFormatter α) := Id.run do
  let mut self := self
  let t'2 := Gen.iso19111.wkt.WktFormatter.start_child (α := α) self
  self := t'2
  self := ({ self with result := self.result.push '"' } : (Gen.iso19111.wkt.WktFormatter α))
  for ch in Rs.chars text do
    if ch = '"' then
      self := ({ self with result := self.result.push '"' } : (Gen.iso19111.wkt.WktFormatter α))
    self := ({ self with result := self.result.push ch } : (Gen.iso19111.wkt.WktFormatter α))
  self := ({ self with result := self.result.push '"' } : (Gen.iso19111.wkt.WktFormatter α))
  return self

def Gen.iso19111.wkt.WktFormatter.end_node {α : Type} [Num α] (self : (Gen.iso19111.wkt.WktFormatter α)) : (Gen.iso19111.wkt.WktFormatter α) := Id.run do
  let mut self := self
  let t'1 := self.stack_has_id.back?
  self := ({ self with stack_has_id := self.stack_has_id.pop } : (Gen.iso19111.wkt.WktFormatter α))
  let t'2 := self.output_id.back?
  self := ({ self with output_id := self.output_id.pop } : (Gen.iso19111.wkt.WktFormatter α))
  self := ({ self with indent_level := self.indent_level - (1 : Int) } : (Gen.iso19111.wkt.WktFormatter α))
  let t'3 := self.stack_empty.back?
  self := ({ self with stack_empty := self.stack_empty.pop } : (Gen.iso19111.wkt.WktFormatter α))
  let empty := t'3.getD false
  let t'4 := self.stack_has_child.back?
  self := ({ self with stack_has_child := self.stack_has_child.pop } : (Gen.iso19111.wkt.WktFormatter α))
  if ¬ (empty = true) then
    self := ({ self with result := self.result.push ']' } : (Gen.iso19111.wkt.WktFormatter α))
  return self

def Gen.iso19111.wkt.format_number {α : Type} [Num α] (value : α) (formatter : (Gen.iso19111.wkt.WktFormatter α)) : String := Id.run do
  let esri := formatter.esri
  if Num.eq value (0.0 : α) then
    if esri = true then
      return "0.0"
    else
      return "0"
  let mut text := (Gen.iso19111.wkt.format_g (α := α)) value (15 : Int)
  if (Rs.contains text (Rs.pStr "9999999999")) = true then
    text := (Gen.iso19111.wkt.format_g (α := α)) value (14 : Int)
  text := Rs.replace text (Rs.pChar 'e') "E"
  if ((esri = true) ∧ (¬ ((Rs.contains text (Rs.pChar '.')) = true))) ∧ (¬ ((Rs.contains text (Rs.pChar 'E')) = true)) then
    text := text ++ ".0"
  return text

def Gen.iso19111.wkt.WktFormatter.add_number {α : Type} [Num α] (self : (Gen.iso19111.wkt.WktFormatter α)) (value : α) : (Gen.iso19111.wkt.WktFormatter α) := Id.run do
  let mut self := self
  let t'2 := Gen.iso19111.wkt.WktFormatter.start_child (α := α) self
  self := t'2
  self := ({ self with result := self.result ++ ((Gen.iso19111.wkt.format_number (α := α)) value self) } : (Gen.iso19111.wkt.WktFormatter α))
  return self

def Gen.iso19111.wkt.WktFormatter.add_raw {α : Type} [Num α] (self : (Gen.iso19111.wkt.WktFormatter α)) (text : String) : (Gen.iso19111.wkt.WktFormatter α) := Id.run do
  let mut self := self
  let t'2 := Gen.iso19111.wkt.WktFormatter.start_child (α := α) self
  self := t'2
  self := ({ self with result := self.result ++ text } : (Gen.iso19111.wkt.WktFormatter α))
  return self

def Gen.iso19111.wkt.WktFormatter.output_id_now {α : Type} [Num α] (self : (Gen.iso19111.wkt.WktFormatter α)) : Bool :=
  (!self.esri) && ((self.output_id.back?).getD false)

def Gen.iso19111.wkt.WktFormatter.write_indent {α : Type} [Num α] (self : (Gen.iso19111.wkt.WktFormatter α)) : (Gen.iso19111.wkt.WktFormatter α) := Id.run do
  let mut self := self
  let width := Rs.imax 0 (Rs.imin (2 ^ 64 - 1) (self.indent_width * ((if 0 ≤ self.indent_level ∧ self.indent_level ≤ (2 ^ 64 - 1) then Except.ok self.indent_level else Except.error ()).toOption.getD (0 : Int))))
  self := ({ self with result := self.result ++ String.ofList (Array.replicate (Int.toNat width) ' ').toList } : (Gen.iso19111.wkt.WktFormatter α))
  return self

def Gen.iso19111.wkt.WktFormatter.start_node {α : Type} [Num α] (self : (Gen.iso19111.wkt.WktFormatter α)) (keyword : String) (id' : Gen.iso19111.wkt.NodeId) : (Gen.iso19111.wkt.WktFormatter α) := Id.run do
  let mut self := self
  let has_id := decide (id' = Gen.iso19111.wkt.NodeId.Present)
  let t'2 := Int.ofNat self.stack_has_child.size - 1
  if 0 ≤ t'2 ∧ t'2 < Int.ofNat self.stack_has_child.size then
    let t'5 := t'2
    if (Rs.idx self.stack_has_child t'5) = true then
      self := ({ self with result := self.result.push ',' } : (Gen.iso19111.wkt.WktFormatter α))
    self := ({ self with stack_has_child := Rs.setIdx self.stack_has_child t'5 true } : (Gen.iso19111.wkt.WktFormatter α))
  else
    if ¬ (self.result.isEmpty = true) then
      self := ({ self with result := self.result.push ',' } : (Gen.iso19111.wkt.WktFormatter α))
      if (self.multi_line = true) ∧ (¬ (keyword.isEmpty = true)) then
        self := ({ self with result := self.result.push '\n' } : (Gen.iso19111.wkt.WktFormatter α))
  if ((self.multi_line = true) ∧ (self.indent_level ≠ (0 : Int))) ∧ (¬ (keyword.isEmpty = true)) then
    if ¬ (self.result.isEmpty = true) then
      self := ({ self with result := self.result.push '\n' } : (Gen.iso19111.wkt.WktFormatter α))
    let t'7 := Gen.iso19111.wkt.WktFormatter.write_indent (α := α) self
    self := t'7
  if ¬ (keyword.isEmpty = true) then
    self := ({ self with result := self.result ++ keyword } : (Gen.iso19111.wkt.WktFormatter α))
    self := ({ self with result := self.result.push '[' } : (Gen.iso19111.wkt.WktFormatter α))
  self := ({ self with indent_level := self.indent_level + (1 : Int) } : (Gen.iso19111.wkt.WktFormatter α))
  self := ({ self with stack_has_child := self.stack_has_child.push false } : (Gen.iso19111.wkt.WktFormatter α))
  self := ({ self with stack_empty := self.stack_empty.push keyword.isEmpty } : (Gen.iso19111.wkt.WktFormatter α))
  let parent_has_id := (self.stack_has_id.back?).getD false
  let top_id := (Rs.getO self.output_id 0).getD true
  let next_id := if (((¬ (self.id_on_top_only = true)) ∧ (self.indent_level ≥ (2 : Int))) ∧ (self.wkt2 = true)) ∧ ((keyword = "METHOD") ∨ (keyword = "PARAMETER")) then top_id else (if (self.indent_level ≥ (2 : Int)) ∧ (self.wkt2 = true) then (top_id && (!parent_has_id)) else ((Gen.iso19111.wkt.WktFormatter.output_id_now (α := α) self) || (self.esri && top_id)))
  let next_id'8 := if self.esri = true then false else next_id
  self := ({ self with output_id := self.output_id.push next_id'8 } : (Gen.iso19111.wkt.WktFormatter α))
  self := ({ self with stack_has_id := self.stack_has_id.push (has_id || parent_has_id) } : (Gen.iso19111.wkt.WktFormatter α))
  return self

def Gen.iso19111.wkt.esri_unit_name {α : Type} [Num α] (name : String) (formatter : (Gen.iso19111.wkt.WktFormatter α)) : String := Id.run do
  if ¬ (formatter.esri = true) then
    return name
  if (Rs.eqIgnoreCase name "degree") = true then
    return "Degree"
  else
    if (Rs.eqIgnoreCase name "grad") = true then
      return "Grad"
    else
      if (Rs.eqIgnoreCase name "metre") = true then
        return "Meter"
      else
        return name

def Gen.iso19111.wkt.WktFormatter.export_unit {α : Type} [Num α] (self : (Gen.iso19111.wkt.WktFormatter α)) (unit : (Gen.iso19111.model.UnitOfMeasure α)) (keyword : (Option String)) : (Gen.iso19111.wkt.WktFormatter α) := Id.run do
  let mut self := self
  let has_id := !unit.code_space.isEmpty
  let node := match keyword with | some keyword'1 => keyword'1 | _ => (if (self.force_unit_keyword = true) ∧ (unit.kind ≠ Gen.iso19111.model.UnitKind.None) then "UNIT" else (match (self.wkt2, unit.kind) with | (true, Gen.iso19111.model.UnitKind.Linear) => "LENGTHUNIT" | (true, Gen.iso19111.model.UnitKind.Angular) => "ANGLEUNIT" | (true, Gen.iso19111.model.UnitKind.Scale) => "SCALEUNIT" | (true, Gen.iso19111.model.UnitKind.Time) => "TIMEUNIT" | (true, Gen.iso19111.model.UnitKind.Parametric) => "PARAMETRICUNIT" | _ => "UNIT"))
  let t'3 := Gen.iso19111.wkt.WktFormatter.start_node (α := α) self node ((Gen.iso19111.wkt.node_from_text (α := α)) unit.code_space)
  self := t'3
  let t'5 := Gen.iso19111.wkt.WktFormatter.add_quoted (α := α) self ((Gen.iso19111.wkt.esri_unit_name (α := α)) unit.name self)
  self := t'5
  if ¬ (((self.wkt2 = true) ∧ (unit.kind = Gen.iso19111.model.UnitKind.Time)) ∧ (Num.eq unit.factor (0.0 : α))) then
    let t'7 := Gen.iso19111.wkt.WktFormatter.add_number (α := α) self unit.factor
    self := t'7
  if (has_id = true) ∧ ((Gen.iso19111.wkt.WktFormatter.output_id_now (α := α) self) = true) then
    let t'9 := Gen.iso19111.wkt.WktFormatter.start_node (α := α) self (if self.wkt2 = true then "ID" else "AUTHORITY") Gen.iso19111.wkt.NodeId.Absent
    self := t'9
    let t'11 := Gen.iso19111.wkt.WktFormatter.add_quoted (α := α) self unit.code_space
    self := t'11
    if (self.wkt2 = true) ∧ (((Gen.iso19111.wkt.is_integer_code (α := α)) unit.code) = true) then
      let t'13 := Gen.iso19111.wkt.WktFormatter.add_raw (α := α) self unit.code
      self := t'13
    else
      let t'15 := Gen.iso19111.wkt.WktFormatter.add_quoted (α := α) self unit.code
      self := t'15
    let t'17 := Gen.iso19111.wkt.WktFormatter.end_node (α := α) self
    self := t'17
  let t'19 := Gen.iso19111.wkt.WktFormatter.end_node (α := α) self
  self := t'19
  return self

def Gen.iso19111.wkt.WktFormatter.export_domain {α : Type} [Num α] (self : (Gen.iso19111.wkt.WktFormatter α)) (domain : (Gen.iso19111.model.ObjectDomain α)) : (Gen.iso19111.wkt.WktFormatter α) := Id.run do
  let mut self := self
  if (domain.scope.isSome = true) ∨ (self.keywords_2019 = true) then
    let t'2 := Gen.iso19111.wkt.WktFormatter.start_node (α := α) self "SCOPE" Gen.iso19111.wkt.NodeId.Absent
    self := t'2
    let t'4 := Gen.iso19111.wkt.WktFormatter.add_quoted (α := α) self (domain.scope.getD "unknown")
    self := t'4
    let t'6 := Gen.iso19111.wkt.WktFormatter.end_node (α := α) self
    self := t'6
  match domain.area with
  | some area =>
    let t'9 := Gen.iso19111.wkt.WktFormatter.start_node (α := α) self "AREA" Gen.iso19111.wkt.NodeId.Absent
    self := t'9
    let t'11 := Gen.iso19111.wkt.WktFormatter.add_quoted (α := α) self area
    self := t'11
    let t'13 := Gen.iso19111.wkt.WktFormatter.end_node (α := α) self
    self := t'13
  | _ =>
    pure ()
  match (domain.south, domain.west, domain.north, domain.east) with
  | (some south, some west, some north, some east) =>
    let t'16 := Gen.iso19111.wkt.WktFormatter.start_node (α := α) self "BBOX" Gen.iso19111.wkt.NodeId.Absent
    self := t'16
    let t'18 := Gen.iso19111.wkt.WktFormatter.add_number (α := α) self south
    self := t'18
    let t'20 := Gen.iso19111.wkt.WktFormatter.add_number (α := α) self west
    self := t'20
    let t'22 := Gen.iso19111.wkt.WktFormatter.add_number (α := α) self north
    self := t'22
    let t'24 := Gen.iso19111.wkt.WktFormatter.add_number (α := α) self east
    self := t'24
    let t'26 := Gen.iso19111.wkt.WktFormatter.end_node (α := α) self
    self := t'26
  | _ =>
    pure ()
  match domain.vertical with
  | some vertical =>
    let t'29 := Gen.iso19111.wkt.WktFormatter.start_node (α := α) self "VERTICALEXTENT" Gen.iso19111.wkt.NodeId.Absent
    self := t'29
    let t'31 := Gen.iso19111.wkt.WktFormatter.add_number (α := α) self vertical.minimum
    self := t'31
    let t'33 := Gen.iso19111.wkt.WktFormatter.add_number (α := α) self vertical.maximum
    self := t'33
    let t'35 := Gen.iso19111.wkt.WktFormatter.export_unit (α := α) self vertical.unit none
    self := t'35
    let t'37 := Gen.iso19111.wkt.WktFormatter.end_node (α := α) self
    self := t'37
  | _ =>
    pure ()
  match domain.temporal with
  | some temporal =>
    let t'41 := Gen.iso19111.wkt.WktFormatter.start_node (α := α) self "TIMEEXTENT" Gen.iso19111.wkt.NodeId.Absent
    self := t'41
    let t'43 := Gen.iso19111.wkt.WktFormatter.add_raw (α := α) self temporal.start
    self := t'43
    let t'45 := Gen.iso19111.wkt.WktFormatter.add_raw (α := α) self temporal.stop
    self := t'45
    let t'47 := Gen.iso19111.wkt.WktFormatter.end_node (α := α) self
    self := t'47
  | _ =>
    pure ()
  return self

def Gen.iso19111.wkt.WktFormatter.split_authority {α : Type} [Num α] (self : (Gen.iso19111.wkt.WktFormatter α)) (code_space : String) : (String × (Option String)) := Id.run do
  match self.db with
  | some db =>
    match Gen.iso19111.factory.DatabaseContext.authority_and_version (α := α) db code_space with
    | some (authority, version) =>
      return (authority, some version)
    | _ =>
      pure ()
  | _ =>
    pure ()
  return (code_space, none)

def Gen.iso19111.wkt.WktFormatter.format_ids {α : Type} [Num α] (self : (Gen.iso19111.wkt.WktFormatter α)) (identifiers : (Array Gen.iso19111.model.Identifier)) : (Gen.iso19111.wkt.WktFormatter α) := Id.run do
  let mut self := self
  if ¬ ((Gen.iso19111.wkt.WktFormatter.output_id_now (α := α) self) = true) then
    return self
  for identifier in identifiers do
    let (code_space, version) := match identifier.version with | some version => (identifier.code_space, some version) | _ => Gen.iso19111.wkt.WktFormatter.split_authority (α := α) self identifier.code_space
    let t'2 := Gen.iso19111.wkt.WktFormatter.start_node (α := α) self (if self.wkt2 = true then "ID" else "AUTHORITY") Gen.iso19111.wkt.NodeId.Absent
    self := t'2
    let t'4 := Gen.iso19111.wkt.WktFormatter.add_quoted (α := α) self code_space
    self := t'4
    if (self.wkt2 = true) ∧ (((Gen.iso19111.wkt.is_integer_code (α := α)) identifier.code) = true) then
      let t'6 := Gen.iso19111.wkt.WktFormatter.add_raw (α := α) self identifier.code
      self := t'6
    else
      let t'8 := Gen.iso19111.wkt.WktFormatter.add_quoted (α := α) self identifier.code
      self := t'8
    match version.filter (fun (_ : String) => self.wkt2) with
    | some version'9 =>
      if ((Gen.iso19111.wkt.is_number_token (α := α)) version'9) = true then
        let t'11 := Gen.iso19111.wkt.WktFormatter.add_raw (α := α) self version'9
        self := t'11
      else
        let t'13 := Gen.iso19111.wkt.WktFormatter.add_quoted (α := α) self version'9
        self := t'13
    | _ =>
      pure ()
    let t'15 := Gen.iso19111.wkt.WktFormatter.end_node (α := α) self
    self := t'15
    if ¬ (self.wkt2 = true) then
      break
  return self

def Gen.iso19111.wkt.WktFormatter.base_usage {α : Type} [Num α] (self : (Gen.iso19111.wkt.WktFormatter α)) (identified : (Gen.iso19111.model.Identified α)) : (Gen.iso19111.wkt.WktFormatter α) := Id.run do
  let mut self := self
  let usage := (self.wkt2 && (Gen.iso19111.wkt.WktFormatter.output_id_now (α := α) self)) && (decide (self.usage_disabled = (0 : Int)))
  if usage = true then
    if self.keywords_2019 = true then
      for domain in identified.domains do
        let t'2 := Gen.iso19111.wkt.WktFormatter.start_node (α := α) self "USAGE" Gen.iso19111.wkt.NodeId.Absent
        self := t'2
        let t'4 := Gen.iso19111.wkt.WktFormatter.export_domain (α := α) self domain
        self := t'4
        let t'6 := Gen.iso19111.wkt.WktFormatter.end_node (α := α) self
        self := t'6
    else
      match Rs.getO identified.domains 0 with
      | some domain =>
        let t'9 := Gen.iso19111.wkt.WktFormatter.export_domain (α := α) self domain
        self := t'9
      | _ =>
        pure ()
  let t'12 := Gen.iso19111.wkt.WktFormatter.format_ids (α := α) self identified.identifiers
  self := t'12
  if (usage = true) ∧ (¬ (identified.remarks.isEmpty = true)) then
    let t'14 := Gen.iso19111.wkt.WktFormatter.start_node (α := α) self "REMARK" Gen.iso19111.wkt.NodeId.Absent
    self := t'14
    let t'16 := Gen.iso19111.wkt.WktFormatter.add_quoted (α := α) self identified.remarks
    self := t'16
    let t'18 := Gen.iso19111.wkt.WktFormatter.end_node (α := α) self
    self := t'18
  return self

def Gen.iso19111.wkt.WktFormatter.simul_cur_node_has_id_cleared {α : Type} [Num α] (self : (Gen.iso19111.wkt.WktFormatter α)) : (Gen.iso19111.wkt.WktFormatter α) := Id.run do
  let mut self := self
  let t'2 := Int.ofNat self.stack_has_id.size - 1
  if 0 ≤ t'2 ∧ t'2 < Int.ofNat self.stack_has_id.size then
    let t'5 := t'2
    self := ({ self with stack_has_id := Rs.setIdx self.stack_has_id t'5 false } : (Gen.iso19111.wkt.WktFormatter α))
  return self

def Gen.iso19111.wkt.top_has_id {α : Type} [Num α] (formatter : (Gen.iso19111.wkt.WktFormatter α)) : Bool :=
  (Rs.getO formatter.stack_has_id (1 : Int)).getD false

def Gen.iso19111.wkt.add_measure {α : Type} [Num α] (measure : (Gen.iso19111.model.Measure α)) (formatter : (Gen.iso19111.wkt.WktFormatter α)) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.wkt.WktFormatter α)) := do
  let mut formatter := formatter
  if formatter.abridged = true then
    let t'1 := measure.unit.kind
    match t'1 with
    | Gen.iso19111.model.UnitKind.Linear =>
      let t'4 := Gen.iso19111.wkt.WktFormatter.add_number (α := α) formatter (Gen.iso19111.model.Measure.si_value (α := α) measure)
      formatter := t'4
    | Gen.iso19111.model.UnitKind.Angular =>
      let seconds := ({ name := "arc-second", factor := (Gen.iso19111.model.UnitOfMeasure.degree (α := α)).factor / (3600.0 : α), kind := Gen.iso19111.model.UnitKind.Angular, code_space := "", code := "" } : (Gen.iso19111.model.UnitOfMeasure α))
      let t'7 := Gen.iso19111.wkt.WktFormatter.add_number (α := α) formatter (Gen.iso19111.model.Measure.convert_to (α := α) measure seconds)
      formatter := t'7
    | Gen.iso19111.model.UnitKind.Scale =>
      if (measure.unit.name = "parts per million") then
        let t'10 := Gen.iso19111.wkt.WktFormatter.add_number (α := α) formatter ((1.0 : α) + (measure.value * (1.0e-6 : α)))
        formatter := t'10
      else
        match t'1 with
        | _ =>
          let t'13 := Gen.iso19111.wkt.WktFormatter.add_number (α := α) formatter measure.value
          formatter := t'13
    | _ =>
      match t'1 with
      | _ =>
        let t'16 := Gen.iso19111.wkt.WktFormatter.add_number (α := α) formatter measure.value
        formatter := t'16
    return formatter
  if formatter.wkt2 = true then
    let t'18 := Gen.iso19111.wkt.WktFormatter.add_number (α := α) formatter measure.value
    formatter := t'18
    let unitless := (decide (measure.unit.kind = Gen.iso19111.model.UnitKind.None)) || ((decide (measure.unit.kind = Gen.iso19111.model.UnitKind.Unknown)) && measure.unit.name.isEmpty)
    if ¬ (unitless = true) then
      let linear := (formatter.axis_linear.back?).getD (Gen.iso19111.model.UnitOfMeasure.metre (α := α))
      let angular := (formatter.axis_angular.back?).getD (Gen.iso19111.model.UnitOfMeasure.degree (α := α))
      let omit' := formatter.omit_parameter_unit_if_axis && (((decide ((Gen.iso19111.model.UnitOfMeasure.name' (α := α) measure.unit) = "unity")) || (Gen.iso19111.model.UnitOfMeasure.same_name (α := α) measure.unit linear)) || (Gen.iso19111.model.UnitOfMeasure.same_name (α := α) measure.unit angular))
      if ¬ (omit' = true) then
        let t'20 := Gen.iso19111.wkt.WktFormatter.export_unit (α := α) formatter measure.unit none
        formatter := t'20
    return formatter
  match measure.unit.kind with
  | Gen.iso19111.model.UnitKind.Linear =>
    let target := (formatter.axis_linear.back?).getD (Gen.iso19111.model.UnitOfMeasure.metre (α := α))
    if Num.eq target.factor (0.0 : α) then
      throw (Gen.iso19111.model.FactoryError.Format "cannot convert a parameter into the target linear unit")
    let t'23 := Gen.iso19111.wkt.WktFormatter.add_number (α := α) formatter (Gen.iso19111.model.Measure.convert_to (α := α) measure target)
    formatter := t'23
  | Gen.iso19111.model.UnitKind.Angular =>
    let target := (formatter.axis_angular.back?).getD (Gen.iso19111.model.UnitOfMeasure.degree (α := α))
    if Num.eq target.factor (0.0 : α) then
      throw (Gen.iso19111.model.FactoryError.Format "cannot convert a parameter into the target angular unit")
    let t'26 := Gen.iso19111.wkt.WktFormatter.add_number (α := α) formatter (Gen.iso19111.model.Measure.convert_to (α := α) measure target)
    formatter := t'26
  | _ =>
    let t'29 := Gen.iso19111.wkt.WktFormatter.add_number (α := α) formatter (Gen.iso19111.model.Measure.si_value (α := α) measure)
    formatter := t'29
  return formatter

def Gen.iso19111.wkt.add_parameter_value {α : Type} [Num α] (parameter : (Gen.iso19111.model.Parameter α)) (formatter : (Gen.iso19111.wkt.WktFormatter α)) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.wkt.WktFormatter α)) := do
  let mut formatter := formatter
  match parameter.value with
  | Gen.iso19111.model.ParameterValue.Measure measure =>
    let t'4 := Gen.iso19111.wkt.add_measure (α := α) measure formatter
    match t'4 with
    | .ok t'3 =>
      formatter := t'3
    | .error _ => pure ()
    Except.map (fun _ => ()) t'4
    return formatter
  | Gen.iso19111.model.ParameterValue.String text | Gen.iso19111.model.ParameterValue.Filename text =>
    let t'7 := Gen.iso19111.wkt.WktFormatter.add_quoted (α := α) formatter text
    formatter := t'7
    return formatter
  | Gen.iso19111.model.ParameterValue.Integer value =>
    let t'10 := Gen.iso19111.wkt.WktFormatter.add_raw (α := α) formatter (toString value)
    formatter := t'10
    return formatter
  | Gen.iso19111.model.ParameterValue.Boolean _ =>
    throw (Gen.iso19111.model.FactoryError.Format "boolean parameter value not handled")

def Gen.iso19111.wkt.export_parameter {α : Type} [Num α] (parameter : (Gen.iso19111.model.Parameter α)) (formatter : (Gen.iso19111.wkt.WktFormatter α)) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.wkt.WktFormatter α)) := do
  let mut formatter := formatter
  let keyword := if (formatter.wkt2 = true) ∧ ((match parameter.value with | Gen.iso19111.model.ParameterValue.Filename _ => true | _ => false) = true) then "PARAMETERFILE" else "PARAMETER"
  let t'2 := Gen.iso19111.wkt.WktFormatter.start_node (α := α) formatter keyword ((Gen.iso19111.wkt.node_from_text (α := α)) parameter.code)
  formatter := t'2
  let t'4 := Gen.iso19111.wkt.WktFormatter.add_quoted (α := α) formatter parameter.name
  formatter := t'4
  let t'6 ← Gen.iso19111.wkt.add_parameter_value (α := α) parameter formatter
  formatter := t'6
  if ((Gen.iso19111.wkt.WktFormatter.output_id_now (α := α) formatter) = true) ∧ (((Gen.iso19111.wkt.has_code (α := α)) parameter.code) = true) then
    let t'8 := Gen.iso19111.wkt.WktFormatter.start_node (α := α) formatter "ID" Gen.iso19111.wkt.NodeId.Absent
    formatter := t'8
    let t'10 := Gen.iso19111.wkt.WktFormatter.add_quoted (α := α) formatter parameter.code_space
    formatter := t'10
    if ((Gen.iso19111.wkt.is_integer_code (α := α)) parameter.code) = true then
      let t'12 := Gen.iso19111.wkt.WktFormatter.add_raw (α := α) formatter parameter.code
      formatter := t'12
    else
      let t'14 := Gen.iso19111.wkt.WktFormatter.add_quoted (α := α) formatter parameter.code
      formatter := t'14
    let t'16 := Gen.iso19111.wkt.WktFormatter.end_node (α := α) formatter
    formatter := t'16
  let t'18 := Gen.iso19111.wkt.WktFormatter.end_node (α := α) formatter
  formatter := t'18
  return formatter

def Gen.iso19111.wkt.export_interpolation_parameter {α : Type} [Num α] (transformation : (Gen.iso19111.model.Transformation α)) (formatter : (Gen.iso19111.wkt.WktFormatter α)) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.wkt.WktFormatter α)) := do
  let mut formatter := formatter
  let present := transformation.parameters.any (fun (parameter : (Gen.iso19111.model.Parameter α)) => ((match Gen.iso19111.model.Parameter.code' (α := α) parameter with | "1048" | "1037" => true | _ => false) || (decide ((Gen.iso19111.model.Parameter.name' (α := α) parameter) = "EPSG code for Interpolation CRS"))) || (decide ((Gen.iso19111.model.Parameter.name' (α := α) parameter) = "EPSG code for Horizontal CRS")))
  if present = true then
    return formatter
  let some crs := Gen.iso19111.model.Transformation.interpolation_crs (α := α) transformation
    | return formatter
  let some identifier := Gen.iso19111.model.Crs.authority_code (α := α) crs "EPSG"
    | return formatter
  let .ok code := Rs.parseInt (-(2 ^ 63)) (2 ^ 63 - 1) (Gen.iso19111.model.Identifier.code' (α := α) identifier)
    | return formatter
  if code = (0 : Int) then
    return formatter
  let horizontal := decide ((Gen.iso19111.model.OperationMethod.code' (α := α) transformation.method) = "1046")
  let (name, param_code) := if horizontal = true then ("EPSG code for Horizontal CRS", "1037") else ("EPSG code for Interpolation CRS", "1048")
  let t'4 := Gen.iso19111.wkt.export_parameter (α := α) ({ name := name, code_space := "EPSG", code := param_code, value := (Gen.iso19111.model.ParameterValue.integer (α := α)) code } : (Gen.iso19111.model.Parameter α)) formatter
  match t'4 with
  | .ok t'3 =>
    formatter := t'3
  | .error _ => pure ()
  Except.map (fun _ => ()) t'4
  return formatter

def Gen.iso19111.wkt.export_method {α : Type} [Num α] (method : (Gen.iso19111.model.OperationMethod α)) (formatter : (Gen.iso19111.wkt.WktFormatter α)) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.wkt.WktFormatter α)) := do
  let mut formatter := formatter
  let keyword := if formatter.wkt2 = true then "METHOD" else "PROJECTION"
  let t'2 := Gen.iso19111.wkt.WktFormatter.start_node (α := α) formatter keyword ((Gen.iso19111.wkt.node_from_text (α := α)) method.code)
  formatter := t'2
  let mut t'3 : String := default
  if formatter.wkt2 = true then
    t'3 := method.name
  else
    let t'4 ← (Gen.iso19111.wkt.wkt1_method_name (α := α)) method
    t'3 := t'4
  let name := t'3
  let t'6 := Gen.iso19111.wkt.WktFormatter.add_quoted (α := α) formatter name
  formatter := t'6
  if ((Gen.iso19111.wkt.WktFormatter.output_id_now (α := α) formatter) = true) ∧ (((Gen.iso19111.wkt.has_code (α := α)) method.code) = true) then
    let t'8 := Gen.iso19111.wkt.WktFormatter.start_node (α := α) formatter "ID" Gen.iso19111.wkt.NodeId.Absent
    formatter := t'8
    let t'10 := Gen.iso19111.wkt.WktFormatter.add_quoted (α := α) formatter method.code_space
    formatter := t'10
    if ((Gen.iso19111.wkt.is_integer_code (α := α)) method.code) = true then
      let t'12 := Gen.iso19111.wkt.WktFormatter.add_raw (α := α) formatter method.code
      formatter := t'12
    else
      let t'14 := Gen.iso19111.wkt.WktFormatter.add_quoted (α := α) formatter method.code
      formatter := t'14
    let t'16 := Gen.iso19111.wkt.WktFormatter.end_node (α := α) formatter
    formatter := t'16
  let t'18 := Gen.iso19111.wkt.WktFormatter.end_node (α := α) formatter
  formatter := t'18
  return formatter

def Gen.iso19111.wkt.write_esri_value {α : Type} [Num α] (conversion : (Gen.iso19111.model.Conversion α)) (esri_name : String) (wkt2_name : String) (epsg_code : Int) (formatter : (Gen.iso19111.wkt.WktFormatter α)) : (Gen.iso19111.wkt.WktFormatter α) := Id.run do
  let mut formatter := formatter
  let some (Gen.iso19111.model.ParameterValue.Measure measure) := Option.map (fun (parameter : (Gen.iso19111.model.Parameter α)) => parameter.value) ((Gen.iso19111.esri_parammap.find_parameter (α := α)) conversion wkt2_name epsg_code)
    | let scale := Rs.contains (Rs.lower esri_name) (Rs.pStr "scale")
      let t'2 := Gen.iso19111.wkt.WktFormatter.add_number (α := α) formatter (if scale = true then (1.0 : α) else (0.0 : α))
      formatter := t'2
      return formatter
  match measure.unit.kind with
  | Gen.iso19111.model.UnitKind.Linear =>
    let target := (formatter.axis_linear.back?).getD (Gen.iso19111.model.UnitOfMeasure.metre (α := α))
    let t'5 := Gen.iso19111.wkt.WktFormatter.add_number (α := α) formatter (Gen.iso19111.model.Measure.convert_to (α := α) measure target)
    formatter := t'5
  | Gen.iso19111.model.UnitKind.Angular =>
    let target := (formatter.axis_angular.back?).getD (Gen.iso19111.model.UnitOfMeasure.degree (α := α))
    let mut angle := Gen.iso19111.model.Measure.convert_to (α := α) measure target
    if Num.eq target.factor (Gen.iso19111.model.UnitOfMeasure.degree (α := α)).factor then
      if angle > (180.0 : α) then
        angle := angle - (360.0 : α)
      else
        if angle < (-180.0 : α) then
          angle := angle + (360.0 : α)
    let t'8 := Gen.iso19111.wkt.WktFormatter.add_number (α := α) formatter angle
    formatter := t'8
  | _ =>
    let t'11 := Gen.iso19111.wkt.WktFormatter.add_number (α := α) formatter (Gen.iso19111.model.Measure.si_value (α := α) measure)
    formatter := t'11
  return formatter

def Gen.iso19111.wkt.export_esri_method {α : Type} [Num α] (conversion : (Gen.iso19111.model.Conversion α)) (choice : Gen.iso19111.esri_parammap.EsriChoice) (formatter : (Gen.iso19111.wkt.WktFormatter α)) : (Gen.iso19111.wkt.WktFormatter α) := Id.run do
  let mut formatter := formatter
  let t'2 := Gen.iso19111.wkt.WktFormatter.start_node (α := α) formatter "PROJECTION" Gen.iso19111.wkt.NodeId.Absent
  formatter := t'2
  let t'4 := Gen.iso19111.wkt.WktFormatter.add_quoted (α := α) formatter choice.name
  formatter := t'4
  let t'6 := Gen.iso19111.wkt.WktFormatter.end_node (α := α) formatter
  formatter := t'6
  for param in choice.params do
    let t'8 := Gen.iso19111.wkt.WktFormatter.start_node (α := α) formatter "PARAMETER" Gen.iso19111.wkt.NodeId.Absent
    formatter := t'8
    match param with
    | Gen.iso19111.esri_parammap.EsriParam.Value esri_name wkt2_name epsg_code | Gen.iso19111.esri_parammap.EsriParam.Defaulted esri_name wkt2_name epsg_code _ =>
      let t'11 := Gen.iso19111.wkt.WktFormatter.add_quoted (α := α) formatter esri_name
      formatter := t'11
      let t'13 := Gen.iso19111.wkt.write_esri_value (α := α) conversion esri_name wkt2_name epsg_code formatter
      formatter := t'13
    | Gen.iso19111.esri_parammap.EsriParam.Fixed esri_name text =>
      let t'16 := Gen.iso19111.wkt.WktFormatter.add_quoted (α := α) formatter esri_name
      formatter := t'16
      let t'18 := Gen.iso19111.wkt.WktFormatter.add_raw (α := α) formatter text
      formatter := t'18
    let t'20 := Gen.iso19111.wkt.WktFormatter.end_node (α := α) formatter
    formatter := t'20
  return formatter

def Gen.iso19111.wkt.write_wkt1_parameter {α : Type} [Num α] (formatter : (Gen.iso19111.wkt.WktFormatter α)) (name : String) (value : α) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.wkt.WktFormatter α)) := do
  let mut formatter := formatter
  let t'2 := Gen.iso19111.wkt.WktFormatter.start_node (α := α) formatter "PARAMETER" Gen.iso19111.wkt.NodeId.Absent
  formatter := t'2
  let t'4 := Gen.iso19111.wkt.WktFormatter.add_quoted (α := α) formatter name
  formatter := t'4
  let t'6 := Gen.iso19111.wkt.WktFormatter.add_number (α := α) formatter value
  formatter := t'6
  let t'8 := Gen.iso19111.wkt.WktFormatter.end_node (α := α) formatter
  formatter := t'8
  return formatter

def Gen.iso19111.wkt.export_interpolation_code {α : Type} [Num α] (conversion : (Gen.iso19111.model.Conversion α)) (formatter : (Gen.iso19111.wkt.WktFormatter α)) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.wkt.WktFormatter α)) := do
  let mut formatter := formatter
  let some crs := Gen.iso19111.model.Conversion.interpolation_crs (α := α) conversion
    | return formatter
  let is_code_parameter := fun (parameter : (Gen.iso19111.model.Parameter α)) => (decide (parameter.code_space = "EPSG")) && (match parameter.code with | "1048" | "1037" => true | _ => false)
  if (conversion.parameters.any is_code_parameter) = true then
    return formatter
  let some code := (Gen.iso19111.model.Crs.authority_code (α := α) crs "EPSG").bind (fun (identifier : Gen.iso19111.model.Identifier) => (Rs.parseInt (-(2 ^ 63)) (2 ^ 63 - 1) (Gen.iso19111.model.Identifier.code' (α := α) identifier)).toOption)
    | return formatter
  let (name, parameter_code) := if conversion.method.code = "1046" then ("EPSG code for Horizontal CRS", "1037") else ("EPSG code for Interpolation CRS", "1048")
  let t'4 := Gen.iso19111.wkt.export_parameter (α := α) ({ name := name, code_space := "EPSG", code := parameter_code, value := Gen.iso19111.model.ParameterValue.Integer code } : (Gen.iso19111.model.Parameter α)) formatter
  match t'4 with
  | .ok t'3 =>
    formatter := t'3
  | .error _ => pure ()
  Except.map (fun _ => ()) t'4
  return formatter

def Gen.iso19111.wkt.cs_wkt2_type {α : Type} [Num α] (cs : (Gen.iso19111.model.CoordinateSystem α)) (formatter : (Gen.iso19111.wkt.WktFormatter α)) : String := Id.run do
  match cs with
  | Gen.iso19111.model.CoordinateSystem.Temporal cs'1 =>
    if ¬ (formatter.keywords_2019 = true) then
      return "temporal"
    match Gen.iso19111.niche.TemporalCS.kind' (α := α) cs'1 with
    | Gen.iso19111.niche.TemporalCsKind.DateTime =>
      return "TemporalDateTime"
    | Gen.iso19111.niche.TemporalCsKind.Count =>
      return "TemporalCount"
    | Gen.iso19111.niche.TemporalCsKind.Measure =>
      return "TemporalMeasure"
  | _ =>
    pure ()
  return Gen.iso19111.model.CoordinateSystem.wkt2_type (α := α) cs

def Gen.iso19111.wkt.WktFormatter.output_unit_now {α : Type} [Num α] (self : (Gen.iso19111.wkt.WktFormatter α)) : Bool :=
  (self.output_unit.back?).getD false

def Gen.iso19111.wkt.export_axis {α : Type} [Num α] (axis : (Gen.iso19111.model.Axis α)) (order : Int) (abbrev' : Gen.iso19111.wkt.AxisAbbrev) (formatter : (Gen.iso19111.wkt.WktFormatter α)) : (Gen.iso19111.wkt.WktFormatter α) := Id.run do
  let mut formatter := formatter
  let suppress_abbrev := decide (abbrev' = Gen.iso19111.wkt.AxisAbbrev.Hide)
  let t'2 := Gen.iso19111.wkt.WktFormatter.start_node (α := α) formatter "AXIS" Gen.iso19111.wkt.NodeId.Absent
  formatter := t'2
  let mut designation : String := ""
  if ¬ ((Gen.iso19111.model.Axis.name' (α := α) axis).isEmpty = true) then
    if formatter.wkt2 = true then
      let mut chars := Rs.chars (Gen.iso19111.model.Axis.name' (α := α) axis)
      let t'3 := Rs.getO chars 0
      chars := Rs.slice chars 1 (Int.ofNat chars.size)
      match t'3 with
      | some first =>
        designation := designation.push (Rs.lowerC first)
        designation := designation ++ (String.ofList chars.toList)
      | _ =>
        pure ()
    else
      if (Gen.iso19111.model.Axis.name' (α := α) axis) = "Geodetic latitude" then
        designation := designation ++ "Latitude"
      else
        if (Gen.iso19111.model.Axis.name' (α := α) axis) = "Geodetic longitude" then
          designation := designation ++ "Longitude"
        else
          designation := designation ++ (Gen.iso19111.model.Axis.name' (α := α) axis)
  let geocentric := match Gen.iso19111.model.Axis.direction' (α := α) axis with | "geocentricX" | "geocentricY" | "geocentricZ" => true | _ => false
  let easting_northing := (((decide (order = (1 : Int))) && (decide ((Gen.iso19111.model.Axis.name' (α := α) axis) = "Easting"))) && (decide ((Gen.iso19111.model.Axis.abbreviation' (α := α) axis) = "E"))) || (((decide (order = (2 : Int))) && (decide ((Gen.iso19111.model.Axis.name' (α := α) axis) = "Northing"))) && (decide ((Gen.iso19111.model.Axis.abbreviation' (α := α) axis) = "N")))
  if ((formatter.wkt2 = true) ∧ (¬ (suppress_abbrev = true))) ∧ (¬ ((Gen.iso19111.model.Axis.abbreviation' (α := α) axis).isEmpty = true)) then
    let latitude := (decide ((Gen.iso19111.model.Axis.name' (α := α) axis) = "Latitude")) || (decide ((Gen.iso19111.model.Axis.name' (α := α) axis) = "Longitude"))
    if ¬ (latitude = true) then
      if (geocentric = true) ∨ (easting_northing = true) then
        designation := "(" ++ (Gen.iso19111.model.Axis.abbreviation' (α := α) axis) ++ ")"
      else
        if ¬ (designation.isEmpty = true) then
          designation := designation.push ' '
        designation := designation.push '('
        designation := designation ++ (Gen.iso19111.model.Axis.abbreviation' (α := α) axis)
        designation := designation.push ')'
  let t'7 := Gen.iso19111.wkt.WktFormatter.add_quoted (α := α) formatter designation
  formatter := t'7
  let mut direction := Gen.iso19111.model.Axis.direction' (α := α) axis
  if ¬ (formatter.wkt2 = true) then
    direction := Rs.upper direction
    if (Gen.iso19111.model.Axis.direction' (α := α) axis) = "geocentricZ" then
      direction := "NORTH"
    else
      if ¬ ((match direction with | "NORTH" | "SOUTH" | "EAST" | "WEST" | "UP" | "DOWN" | "OTHER" => true | _ => false) = true) then
        direction := "OTHER"
  let t'9 := Gen.iso19111.wkt.WktFormatter.add_raw (α := α) formatter direction
  formatter := t'9
  if formatter.wkt2 = true then
    match axis.meridian with
    | some meridian =>
      let t'12 := Gen.iso19111.wkt.WktFormatter.start_node (α := α) formatter "MERIDIAN" Gen.iso19111.wkt.NodeId.Absent
      formatter := t'12
      let t'14 := Gen.iso19111.wkt.WktFormatter.add_number (α := α) formatter meridian.longitude.value
      formatter := t'14
      let t'16 := Gen.iso19111.wkt.WktFormatter.export_unit (α := α) formatter meridian.longitude.unit (some "ANGLEUNIT")
      formatter := t'16
      let t'18 := Gen.iso19111.wkt.WktFormatter.end_node (α := α) formatter
      formatter := t'18
    | _ =>
      pure ()
  if (formatter.output_axis_order = true) ∧ (order > (0 : Int)) then
    let t'21 := Gen.iso19111.wkt.WktFormatter.start_node (α := α) formatter "ORDER" Gen.iso19111.wkt.NodeId.Absent
    formatter := t'21
    let t'23 := Gen.iso19111.wkt.WktFormatter.add_raw (α := α) formatter (toString order)
    formatter := t'23
    let t'25 := Gen.iso19111.wkt.WktFormatter.end_node (α := α) formatter
    formatter := t'25
  if ((Gen.iso19111.wkt.WktFormatter.output_unit_now (α := α) formatter) = true) ∧ ((Gen.iso19111.model.UnitOfMeasure.kind' (α := α) (Gen.iso19111.model.Axis.unit' (α := α) axis)) ≠ Gen.iso19111.model.UnitKind.None) then
    let t'27 := Gen.iso19111.wkt.WktFormatter.export_unit (α := α) formatter (Gen.iso19111.model.Axis.unit' (α := α) axis) none
    formatter := t'27
  if (formatter.wkt2 = true) ∧ (formatter.keywords_2019 = true) then
    match axis.minimum with
    | some minimum =>
      let t'30 := Gen.iso19111.wkt.WktFormatter.start_node (α := α) formatter "AXISMINVALUE" Gen.iso19111.wkt.NodeId.Absent
      formatter := t'30
      let t'32 := Gen.iso19111.wkt.WktFormatter.add_number (α := α) formatter minimum
      formatter := t'32
      let t'34 := Gen.iso19111.wkt.WktFormatter.end_node (α := α) formatter
      formatter := t'34
    | _ =>
      pure ()
    match axis.maximum with
    | some maximum =>
      let t'38 := Gen.iso19111.wkt.WktFormatter.start_node (α := α) formatter "AXISMAXVALUE" Gen.iso19111.wkt.NodeId.Absent
      formatter := t'38
      let t'40 := Gen.iso19111.wkt.WktFormatter.add_number (α := α) formatter maximum
      formatter := t'40
      let t'42 := Gen.iso19111.wkt.WktFormatter.end_node (α := α) formatter
      formatter := t'42
    | _ =>
      pure ()
    if (axis.minimum.isSome = true) ∧ (axis.maximum.isSome = true) then
      match axis.range_meaning with
      | some meaning =>
        let t'46 := Gen.iso19111.wkt.WktFormatter.start_node (α := α) formatter "RANGEMEANING" Gen.iso19111.wkt.NodeId.Absent
        formatter := t'46
        let t'48 := Gen.iso19111.wkt.WktFormatter.add_raw (α := α) formatter meaning
        formatter := t'48
        let t'50 := Gen.iso19111.wkt.WktFormatter.end_node (α := α) formatter
        formatter := t'50
      | _ =>
        pure ()
  let t'53 := Gen.iso19111.wkt.WktFormatter.end_node (α := α) formatter
  formatter := t'53
  return formatter

def Gen.iso19111.wkt.export_cs {α : Type} [Num α] (cs : (Gen.iso19111.model.CoordinateSystem α)) (formatter : (Gen.iso19111.wkt.WktFormatter α)) : (Gen.iso19111.wkt.WktFormatter α) := Id.run do
  let mut formatter := formatter
  if formatter.output_axis ≠ Gen.iso19111.wkt.OutputAxisRule.Yes then
    return formatter
  let axes := Gen.iso19111.model.CoordinateSystem.axes (α := α) cs
  if formatter.wkt2 = true then
    let t'2 := Gen.iso19111.wkt.WktFormatter.start_node (α := α) formatter "CS" ((Gen.iso19111.wkt.node_from_ids (α := α)) (Gen.iso19111.model.CoordinateSystem.identified (α := α) cs).identifiers)
    formatter := t'2
    let t'4 := Gen.iso19111.wkt.WktFormatter.add_raw (α := α) formatter ((Gen.iso19111.wkt.cs_wkt2_type (α := α)) cs formatter)
    formatter := t'4
    let t'6 := Gen.iso19111.wkt.WktFormatter.add_raw (α := α) formatter (toString (Int.ofNat axes.size))
    formatter := t'6
    let t'8 := Gen.iso19111.wkt.WktFormatter.end_node (α := α) formatter
    formatter := t'8
    let t'10 := Gen.iso19111.wkt.WktFormatter.start_node (α := α) formatter "" Gen.iso19111.wkt.NodeId.Absent
    formatter := t'10
  let same_unit := (Option.map (fun (axis : (Gen.iso19111.model.Axis α)) => axes.all (fun (other : (Gen.iso19111.model.Axis α)) => Gen.iso19111.model.UnitOfMeasure.same_name (α := α) (Gen.iso19111.model.Axis.unit' (α := α) other) (Gen.iso19111.model.Axis.unit' (α := α) axis))) (Rs.getO axes 0)).getD true
  let emit_each := formatter.wkt2 && ((!same_unit) || (!formatter.cs_unit_once))
  formatter := ({ formatter with output_unit := formatter.output_unit.push emit_each } : (Gen.iso19111.wkt.WktFormatter α))
  let suppress_abbrev := (((decide ((Int.ofNat axes.size) = (3 : Int))) && ((Option.map (fun (axis : (Gen.iso19111.model.Axis α)) => decide ((Gen.iso19111.model.Axis.name' (α := α) axis) = "Latitude")) (Rs.getO axes 0)).getD false)) && ((Option.map (fun (axis : (Gen.iso19111.model.Axis α)) => decide ((Gen.iso19111.model.Axis.name' (α := α) axis) = "Longitude")) (Rs.getO axes (1 : Int))).getD false)) && ((Option.map (fun (axis : (Gen.iso19111.model.Axis α)) => decide ((Gen.iso19111.model.Axis.name' (α := α) axis) = "Ellipsoidal height")) (Rs.getO axes (2 : Int))).getD false)
  for (index, axis) in axes.mapIdx fun k x => ((k : Int), x) do
    let order := if (formatter.wkt2 = true) ∧ ((Int.ofNat axes.size) > (1 : Int)) then (Rs.imax 0 (Rs.imin (2 ^ 64 - 1) (index + (1 : Int)))) else (0 : Int)
    let abbrev' := if suppress_abbrev = true then Gen.iso19111.wkt.AxisAbbrev.Hide else Gen.iso19111.wkt.AxisAbbrev.Show
    let t'12 := Gen.iso19111.wkt.export_axis (α := α) axis order abbrev' formatter
    formatter := t'12
  if (((formatter.wkt2 = true) ∧ (¬ (axes.isEmpty = true))) ∧ (same_unit = true)) ∧ (formatter.cs_unit_once = true) then
    let t'14 := Gen.iso19111.wkt.WktFormatter.export_unit (α := α) formatter (Gen.iso19111.model.Axis.unit' (α := α) (Rs.idx axes (0 : Int))) none
    formatter := t'14
  let t'15 := formatter.output_unit.back?
  formatter := ({ formatter with output_unit := formatter.output_unit.pop } : (Gen.iso19111.wkt.WktFormatter α))
  if formatter.wkt2 = true then
    let t'17 := Gen.iso19111.wkt.WktFormatter.end_node (α := α) formatter
    formatter := t'17
  return formatter

def Gen.iso19111.wkt.export_engineering_datum {α : Type} [Num α] (datum : (Gen.iso19111.model.EngineeringDatum α)) (formatter : (Gen.iso19111.wkt.WktFormatter α)) : (Gen.iso19111.wkt.WktFormatter α) := Id.run do
  let mut formatter := formatter
  let keyword := if formatter.wkt2 = true then "EDATUM" else "LOCAL_DATUM"
  let t'2 := Gen.iso19111.wkt.WktFormatter.start_node (α := α) formatter keyword ((Gen.iso19111.wkt.node_from_ids (α := α)) datum.identified.identifiers)
  formatter := t'2
  let t'4 := Gen.iso19111.wkt.WktFormatter.add_quoted (α := α) formatter (if (Gen.iso19111.model.EngineeringDatum.name (α := α) datum).isEmpty = true then "unnamed" else (Gen.iso19111.model.EngineeringDatum.name (α := α) datum))
  formatter := t'4
  if formatter.wkt2 = true then
    match Gen.iso19111.model.EngineeringDatum.anchor_definition (α := α) datum with
    | some anchor =>
      let t'7 := Gen.iso19111.wkt.WktFormatter.start_node (α := α) formatter "ANCHOR" Gen.iso19111.wkt.NodeId.Absent
      formatter := t'7
      let t'9 := Gen.iso19111.wkt.WktFormatter.add_quoted (α := α) formatter anchor
      formatter := t'9
      let t'11 := Gen.iso19111.wkt.WktFormatter.end_node (α := α) formatter
      formatter := t'11
    | _ =>
      pure ()
  else
    let t'14 := Gen.iso19111.wkt.WktFormatter.add_raw (α := α) formatter "32767"
    formatter := t'14
  let t'16 := Gen.iso19111.wkt.WktFormatter.end_node (α := α) formatter
  formatter := t'16
  return formatter

def Gen.iso19111.wkt.export_engineering {α : Type} [Num α] (crs : (Gen.iso19111.model.EngineeringCRS α)) (formatter : (Gen.iso19111.wkt.WktFormatter α)) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.wkt.WktFormatter α)) := do
  let mut formatter := formatter
  let keyword := if formatter.wkt2 = true then "ENGCRS" else "LOCAL_CS"
  let t'2 := Gen.iso19111.wkt.WktFormatter.start_node (α := α) formatter keyword ((Gen.iso19111.wkt.node_from_ids (α := α)) crs.identified.identifiers)
  formatter := t'2
  let t'4 := Gen.iso19111.wkt.WktFormatter.add_quoted (α := α) formatter (Gen.iso19111.model.EngineeringCRS.name (α := α) crs)
  formatter := t'4
  if (formatter.wkt2 = true) ∨ ((¬ ((Gen.iso19111.model.EngineeringDatum.name (α := α) crs.datum).isEmpty = true)) ∧ ((Gen.iso19111.model.EngineeringDatum.name (α := α) crs.datum) ≠ "Unknown engineering datum")) then
    let t'6 := Gen.iso19111.wkt.export_engineering_datum (α := α) crs.datum formatter
    formatter := t'6
  if ¬ (formatter.wkt2 = true) then
    match Rs.getO (Gen.iso19111.model.CoordinateSystem.axes (α := α) crs.coordinate_system) 0 with
    | some axis =>
      let t'9 := Gen.iso19111.wkt.WktFormatter.export_unit (α := α) formatter (Gen.iso19111.model.Axis.unit' (α := α) axis) none
      formatter := t'9
    | _ =>
      pure ()
  let previous := formatter.output_axis
  formatter := ({ formatter with output_axis := Gen.iso19111.wkt.OutputAxisRule.Yes } : (Gen.iso19111.wkt.WktFormatter α))
  let t'12 := Gen.iso19111.wkt.export_cs (α := α) crs.coordinate_system formatter
  formatter := t'12
  formatter := ({ formatter with output_axis := previous } : (Gen.iso19111.wkt.WktFormatter α))
  let t'14 := Gen.iso19111.wkt.WktFormatter.base_usage (α := α) formatter crs.identified
  formatter := t'14
  let t'16 := Gen.iso19111.wkt.WktFormatter.end_node (α := α) formatter
  formatter := t'16
  return formatter

def Gen.iso19111.wkt.export_extension_proj4 {α : Type} [Num α] (identified : (Gen.iso19111.model.Identified α)) (formatter : (Gen.iso19111.wkt.WktFormatter α)) : (Gen.iso19111.wkt.WktFormatter α) := Id.run do
  let mut formatter := formatter
  let some extension := identified.extension_proj4
    | return formatter
  if ((extension.isEmpty = true) ∨ (formatter.wkt2 = true)) ∨ (formatter.esri = true) then
    return formatter
  let t'3 := Gen.iso19111.wkt.WktFormatter.start_node (α := α) formatter "EXTENSION" Gen.iso19111.wkt.NodeId.Absent
  formatter := t'3
  let t'5 := Gen.iso19111.wkt.WktFormatter.add_quoted (α := α) formatter "PROJ4"
  formatter := t'5
  let t'7 := Gen.iso19111.wkt.WktFormatter.add_quoted (α := α) formatter extension
  formatter := t'7
  let t'9 := Gen.iso19111.wkt.WktFormatter.end_node (α := α) formatter
  formatter := t'9
  return formatter

def Gen.iso19111.wkt.esri_alias {α : Type} [Num α] (identified : (Gen.iso19111.model.Identified α)) (table : String) (formatter : (Gen.iso19111.wkt.WktFormatter α)) : (Option String) := do
  let t'1 ← formatter.db
  let db := t'1
  match Rs.getO identified.identifiers 0 with
  | some identifier =>
    match Gen.iso19111.factory.DatabaseContext.aliases (α := α) db identifier.code_space identifier.code table "ESRI" with
    | .ok aliases =>
      if (Int.ofNat aliases.size) = (1 : Int) then
        return (← some (Rs.idx aliases (0 : Int)))
    | _ =>
      pure ()
  | _ =>
    pure ()
  (Gen.iso19111.factory.DatabaseContext.alias_from_official_name (α := α) db identified.name table "ESRI").toOption.filter (fun (alias : String) => !alias.isEmpty)

def Gen.iso19111.wkt.esri_official_name {α : Type} [Num α] (name : String) (table : String) (formatter : (Gen.iso19111.wkt.WktFormatter α)) : Bool :=
  (Option.map (fun (db : (Gen.iso19111.factory.DatabaseContext α)) => Gen.iso19111.factory.DatabaseContext.has_single_esri_name (α := α) db table name) formatter.db).getD false

def Gen.iso19111.wkt.export_ellipsoid {α : Type} [Num α] (ellipsoid : (Gen.iso19111.model.Ellipsoid α)) (formatter : (Gen.iso19111.wkt.WktFormatter α)) : (Gen.iso19111.wkt.WktFormatter α) := Id.run do
  let mut formatter := formatter
  let keyword := if formatter.wkt2 = true then "ELLIPSOID" else "SPHEROID"
  let t'2 := Gen.iso19111.wkt.WktFormatter.start_node (α := α) formatter keyword ((Gen.iso19111.wkt.node_from_ids (α := α)) ellipsoid.identified.identifiers)
  formatter := t'2
  let mut name := if (Gen.iso19111.model.Ellipsoid.name (α := α) ellipsoid).isEmpty = true then "unnamed" else (Gen.iso19111.model.Ellipsoid.name (α := α) ellipsoid)
  if formatter.esri = true then
    if name = "WGS 84" then
      name := "WGS_1984"
    else
      match (Gen.iso19111.wkt.esri_alias (α := α)) ellipsoid.identified "ellipsoid" formatter with
      | some alias =>
        name := alias
      | _ =>
        if ¬ (((Gen.iso19111.wkt.esri_official_name (α := α)) name "ellipsoid" formatter) = true) then
          name := (Gen.iso19111.wkt.morph_name_to_esri (α := α)) name
  let t'4 := Gen.iso19111.wkt.WktFormatter.add_quoted (α := α) formatter name
  formatter := t'4
  if formatter.wkt2 = true then
    let t'6 := Gen.iso19111.wkt.WktFormatter.add_number (α := α) formatter ellipsoid.semi_major.value
    formatter := t'6
  else
    let t'8 := Gen.iso19111.wkt.WktFormatter.add_number (α := α) formatter (Gen.iso19111.model.Measure.si_value (α := α) ellipsoid.semi_major)
    formatter := t'8
  let t'10 := Gen.iso19111.wkt.WktFormatter.add_number (α := α) formatter (Gen.iso19111.model.Ellipsoid.inverse_flattening' (α := α) ellipsoid)
  formatter := t'10
  let unit := ellipsoid.semi_major.unit
  if (formatter.wkt2 = true) ∧ (¬ ((formatter.omit_ellipsoid_metre = true) ∧ ((Gen.iso19111.model.UnitOfMeasure.name' (α := α) unit) = "metre"))) then
    let t'12 := Gen.iso19111.wkt.WktFormatter.export_unit (α := α) formatter unit (some "LENGTHUNIT")
    formatter := t'12
  let t'14 := Gen.iso19111.wkt.WktFormatter.format_ids (α := α) formatter ellipsoid.identified.identifiers
  formatter := t'14
  let t'16 := Gen.iso19111.wkt.WktFormatter.end_node (α := α) formatter
  formatter := t'16
  return formatter

def Gen.iso19111.wkt.export_ensemble {α : Type} [Num α] (ensemble : (Gen.iso19111.model.DatumEnsemble α)) (formatter : (Gen.iso19111.wkt.WktFormatter α)) : (Gen.iso19111.wkt.WktFormatter α) := Id.run do
  let mut formatter := formatter
  let t'2 := Gen.iso19111.wkt.WktFormatter.start_node (α := α) formatter "ENSEMBLE" Gen.iso19111.wkt.NodeId.Absent
  formatter := t'2
  let name := if ensemble.identified.name.isEmpty = true then "unnamed" else ensemble.identified.name
  let t'4 := Gen.iso19111.wkt.WktFormatter.add_quoted (α := α) formatter name
  formatter := t'4
  for member in ensemble.members do
    let t'6 := Gen.iso19111.wkt.WktFormatter.start_node (α := α) formatter "MEMBER" ((Gen.iso19111.wkt.node_from_ids (α := α)) (Gen.iso19111.model.Datum.identifiers (α := α) member))
    formatter := t'6
    let member_name := if (Gen.iso19111.model.Datum.name (α := α) member).isEmpty = true then "unnamed" else (Gen.iso19111.model.Datum.name (α := α) member)
    let t'8 := Gen.iso19111.wkt.WktFormatter.add_quoted (α := α) formatter member_name
    formatter := t'8
    let t'10 := Gen.iso19111.wkt.WktFormatter.format_ids (α := α) formatter (Gen.iso19111.model.Datum.identifiers (α := α) member)
    formatter := t'10
    let t'12 := Gen.iso19111.wkt.WktFormatter.end_node (α := α) formatter
    formatter := t'12
  match Rs.getO ensemble.members 0 with
  | some (Gen.iso19111.model.Datum.Geodetic frame) =>
    let t'15 := Gen.iso19111.wkt.export_ellipsoid (α := α) (Gen.iso19111.model.GeodeticReferenceFrame.ellipsoid' (α := α) frame) formatter
    formatter := t'15
  | _ =>
    pure ()
  let t'18 := Gen.iso19111.wkt.WktFormatter.start_node (α := α) formatter "ENSEMBLEACCURACY" Gen.iso19111.wkt.NodeId.Absent
  formatter := t'18
  match ensemble.accuracy_text with
  | some text =>
    let t'21 := Gen.iso19111.wkt.WktFormatter.add_raw (α := α) formatter text
    formatter := t'21
  | none =>
    let t'24 := Gen.iso19111.wkt.WktFormatter.add_number (α := α) formatter ensemble.accuracy
    formatter := t'24
  let t'26 := Gen.iso19111.wkt.WktFormatter.end_node (α := α) formatter
  formatter := t'26
  let t'28 := Gen.iso19111.wkt.WktFormatter.format_ids (α := α) formatter ensemble.identified.identifiers
  formatter := t'28
  let t'30 := Gen.iso19111.wkt.WktFormatter.end_node (α := α) formatter
  formatter := t'30
  return formatter

def Gen.iso19111.wkt.esri_datum_epsg_old_name {α : Type} [Num α] (identified : (Gen.iso19111.model.Identified α)) (db : (Gen.iso19111.factory.DatabaseContext α)) : (Option String) := do
  let t'1 ← Rs.getO identified.identifiers 0
  let identifier := t'1
  let t'2 ← (Gen.iso19111.factory.DatabaseContext.aliases (α := α) db identifier.code_space identifier.code "geodetic_datum" "EPSG_OLD").toOption
  let old_names := t'2
  let t'3 := old_names
  if ¬ ((t'3.size = 1)) then
    return (← none)
  let old_name := Rs.idx t'3 0
  let mut name := old_name
  if name = "European Terrestrial Reference System 1989" then
    name := name ++ " ensemble"
  let t'4 ← (Gen.iso19111.factory.AuthorityFactory.create_objects_from_name (α := α) ((Gen.iso19111.factory.AuthorityFactory.create (α := α)) db "EPSG") name #[Gen.iso19111.factory.ObjectType.GeodeticReferenceFrame] Gen.iso19111.factory.NameMatch.Exact (0 : Int)).toOption
  let candidates := t'4
  (candidates.findSome? (fun (object : (Gen.iso19111.factory.AuthorityObject α)) => (do
          let mut t'5 : (Array Gen.iso19111.model.Identifier) := default
          match object with
          | Gen.iso19111.factory.AuthorityObject.Datum (Gen.iso19111.model.Datum.Geodetic frame) =>
            t'5 := Gen.iso19111.model.GeodeticReferenceFrame.identifiers (α := α) frame
          | Gen.iso19111.factory.AuthorityObject.DatumEnsemble ensemble =>
            t'5 := Gen.iso19111.model.DatumEnsemble.identifiers (α := α) ensemble
          | _ =>
            return (← none)
          let identifiers := t'5
          let t'9 ← Rs.getO identifiers 0
          let first := t'9
          let t'10 ← (Gen.iso19111.factory.DatabaseContext.aliases (α := α) db first.code_space first.code "geodetic_datum" "ESRI").toOption
          let aliases := t'10
          let t'11 := aliases
          if ¬ ((t'11.size = 1)) then
            return (← none)
          let alias := Rs.idx t'11 0
          some alias)))

def Gen.iso19111.wkt.wkt1_datum_name {α : Type} [Num α] (identified : (Gen.iso19111.model.Identified α)) (formatter : (Gen.iso19111.wkt.WktFormatter α)) : String := Id.run do
  if formatter.esri = true then
    if identified.name = "World Geodetic System 1984" then
      return "D_WGS_1984"
    match formatter.db with
    | some db =>
      let alias_of := fun (name : String) => (Gen.iso19111.factory.DatabaseContext.alias_from_official_name (α := α) db name "geodetic_datum" "ESRI").toOption.filter (fun (alias : String) => !alias.isEmpty)
      let without_qualifier := (Rs.find identified.name (Rs.pStr " (")).bind (fun (position : Int) => alias_of (Rs.sliceStr identified.name 0 position))
      match (alias_of identified.name).or without_qualifier with
      | some alias =>
        return alias
      | _ =>
        pure ()
    | _ =>
      pure ()
    if ((Gen.iso19111.wkt.esri_official_name (α := α)) identified.name "geodetic_datum" formatter) = true then
      return identified.name
    match formatter.db.bind (fun (db : (Gen.iso19111.factory.DatabaseContext α)) => (Gen.iso19111.wkt.esri_datum_epsg_old_name (α := α)) identified db) with
    | some name =>
      return name
    | _ =>
      pure ()
    let mut name := (Gen.iso19111.wkt.morph_name_to_esri (α := α)) identified.name
    if ¬ ((Rs.startsWith name (Rs.pStr "D_")) = true) then
      name := Rs.sliceStr name 0 (0 : Int) ++ "D_" ++ Rs.sliceStr name (0 : Int) (Rs.slen name)
    return name
  let mut name := identified.name
  let epsg := (Option.map (fun (identifier : Gen.iso19111.model.Identifier) => decide (identifier.code_space = "EPSG")) (Rs.getO identified.identifiers 0)).getD false
  let matched := identified.identifiers.isEmpty && ((Option.map (fun (db : (Gen.iso19111.factory.DatabaseContext α)) => Gen.iso19111.factory.DatabaseContext.single_epsg_geodetic_datum (α := α) db name) formatter.db).getD false)
  if (epsg = true) ∨ (matched = true) then
    name := (Gen.iso19111.wkt.morph_name_to_esri (α := α)) name
  if name = "World_Geodetic_System_1984" then
    name := "WGS_1984"
  return name

def Gen.iso19111.wkt.export_geodetic_datum {α : Type} [Num α] (datum : (Gen.iso19111.model.GeodeticReferenceFrame α)) (formatter : (Gen.iso19111.wkt.WktFormatter α)) : (Gen.iso19111.wkt.WktFormatter α) := Id.run do
  let mut formatter := formatter
  if (formatter.wkt2 = true) ∧ (formatter.keywords_2019 = true) then
    match datum.frame_epoch with
    | some epoch =>
      let t'3 := Gen.iso19111.wkt.WktFormatter.start_node (α := α) formatter "DYNAMIC" Gen.iso19111.wkt.NodeId.Absent
      formatter := t'3
      let t'5 := Gen.iso19111.wkt.WktFormatter.start_node (α := α) formatter "FRAMEEPOCH" Gen.iso19111.wkt.NodeId.Absent
      formatter := t'5
      let t'7 := Gen.iso19111.wkt.WktFormatter.add_number (α := α) formatter epoch
      formatter := t'7
      let t'9 := Gen.iso19111.wkt.WktFormatter.end_node (α := α) formatter
      formatter := t'9
      match datum.deformation_model with
      | some model =>
        if ¬ (model.isEmpty = true) then
          let t'12 := Gen.iso19111.wkt.WktFormatter.start_node (α := α) formatter "MODEL" Gen.iso19111.wkt.NodeId.Absent
          formatter := t'12
          let t'14 := Gen.iso19111.wkt.WktFormatter.add_quoted (α := α) formatter model
          formatter := t'14
          let t'16 := Gen.iso19111.wkt.WktFormatter.end_node (α := α) formatter
          formatter := t'16
      | _ =>
        pure ()
      let t'19 := Gen.iso19111.wkt.WktFormatter.end_node (α := α) formatter
      formatter := t'19
    | _ =>
      pure ()
  let mut name := if datum.identified.name.isEmpty = true then "unnamed" else datum.identified.name
  if ¬ (formatter.wkt2 = true) then
    name := (Gen.iso19111.wkt.wkt1_datum_name (α := α)) datum.identified formatter
  let t'22 := Gen.iso19111.wkt.WktFormatter.start_node (α := α) formatter "DATUM" ((Gen.iso19111.wkt.node_from_ids (α := α)) datum.identified.identifiers)
  formatter := t'22
  let t'24 := Gen.iso19111.wkt.WktFormatter.add_quoted (α := α) formatter name
  formatter := t'24
  let t'26 := Gen.iso19111.wkt.export_ellipsoid (α := α) datum.ellipsoid formatter
  formatter := t'26
  if ¬ (formatter.wkt2 = true) then
    match formatter.towgs84 with
    | some params =>
      let t'29 := Gen.iso19111.wkt.WktFormatter.start_node (α := α) formatter "TOWGS84" Gen.iso19111.wkt.NodeId.Absent
      formatter := t'29
      for value in params do
        let t'31 := Gen.iso19111.wkt.WktFormatter.add_number (α := α) formatter value
        formatter := t'31
      let t'33 := Gen.iso19111.wkt.WktFormatter.end_node (α := α) formatter
      formatter := t'33
    | _ =>
      pure ()
    match formatter.hdatum_grid with
    | some grid =>
      let t'37 := Gen.iso19111.wkt.WktFormatter.start_node (α := α) formatter "EXTENSION" Gen.iso19111.wkt.NodeId.Absent
      formatter := t'37
      let t'39 := Gen.iso19111.wkt.WktFormatter.add_quoted (α := α) formatter "PROJ4_GRIDS"
      formatter := t'39
      let t'41 := Gen.iso19111.wkt.WktFormatter.add_quoted (α := α) formatter grid
      formatter := t'41
      let t'43 := Gen.iso19111.wkt.WktFormatter.end_node (α := α) formatter
      formatter := t'43
    | _ =>
      pure ()
  if formatter.wkt2 = true then
    match datum.identified.anchor with
    | some anchor =>
      let t'47 := Gen.iso19111.wkt.WktFormatter.start_node (α := α) formatter "ANCHOR" Gen.iso19111.wkt.NodeId.Absent
      formatter := t'47
      let t'49 := Gen.iso19111.wkt.WktFormatter.add_quoted (α := α) formatter anchor
      formatter := t'49
      let t'51 := Gen.iso19111.wkt.WktFormatter.end_node (α := α) formatter
      formatter := t'51
    | _ =>
      pure ()
    if formatter.keywords_2019 = true then
      match datum.identified.anchor_epoch with
      | some epoch =>
        let t'55 := Gen.iso19111.wkt.WktFormatter.start_node (α := α) formatter "ANCHOREPOCH" Gen.iso19111.wkt.NodeId.Absent
        formatter := t'55
        let t'57 := Gen.iso19111.wkt.WktFormatter.add_number (α := α) formatter epoch
        formatter := t'57
        let t'59 := Gen.iso19111.wkt.WktFormatter.end_node (α := α) formatter
        formatter := t'59
      | _ =>
        pure ()
  let t'62 := Gen.iso19111.wkt.WktFormatter.format_ids (α := α) formatter datum.identified.identifiers
  formatter := t'62
  let t'64 := Gen.iso19111.wkt.WktFormatter.end_node (α := α) formatter
  formatter := t'64
  return formatter

def Gen.iso19111.wkt.export_ensemble_as_datum {α : Type} [Num α] (ensemble : (Gen.iso19111.model.DatumEnsemble α)) (formatter : (Gen.iso19111.wkt.WktFormatter α)) : (Gen.iso19111.wkt.WktFormatter α) := Id.run do
  let mut formatter := formatter
  let name := ((Gen.iso19111.model.ensemble_name_as_datum (α := α)) (Gen.iso19111.model.DatumEnsemble.name (α := α) ensemble)).getD (Gen.iso19111.model.DatumEnsemble.name (α := α) ensemble)
  let mut identified := ensemble.identified
  identified := ({ identified with name := name } : (Gen.iso19111.model.Identified α))
  match Rs.getO ensemble.members 0 with
  | some (Gen.iso19111.model.Datum.Geodetic frame) =>
    let synthetic := ({ identified := identified, ellipsoid := frame.ellipsoid, prime_meridian := frame.prime_meridian, frame_epoch := none, deformation_model := none } : (Gen.iso19111.model.GeodeticReferenceFrame α))
    let t'3 := Gen.iso19111.wkt.export_geodetic_datum (α := α) synthetic formatter
    formatter := t'3
  | _ =>
    pure ()
  return formatter

def Gen.iso19111.wkt.export_geodetic_anchor {α : Type} [Num α] (datum : (Option (Gen.iso19111.model.GeodeticReferenceFrame α))) (ensemble : (Option (Gen.iso19111.model.DatumEnsemble α))) (formatter : (Gen.iso19111.wkt.WktFormatter α)) : (Gen.iso19111.wkt.WktFormatter α) := Id.run do
  let mut formatter := formatter
  match datum with
  | some datum'1 =>
    let t'4 := Gen.iso19111.wkt.export_geodetic_datum (α := α) datum'1 formatter
    formatter := t'4
  | _ =>
    match ensemble with
    | some ensemble'6 =>
      if (¬ (formatter.wkt2 = true)) ∨ (¬ (formatter.keywords_2019 = true)) then
        let t'9 := Gen.iso19111.wkt.export_ensemble_as_datum (α := α) ensemble'6 formatter
        formatter := t'9
      else
        let t'11 := Gen.iso19111.wkt.export_ensemble (α := α) ensemble'6 formatter
        formatter := t'11
    | _ =>
      pure ()
  return formatter

def Gen.iso19111.wkt.export_prime_meridian {α : Type} [Num α] (meridian : (Gen.iso19111.model.PrimeMeridian α)) (formatter : (Gen.iso19111.wkt.WktFormatter α)) : (Gen.iso19111.wkt.WktFormatter α) := Id.run do
  let mut formatter := formatter
  let mut name := if (Gen.iso19111.model.PrimeMeridian.name (α := α) meridian).isEmpty = true then "Greenwich" else (Gen.iso19111.model.PrimeMeridian.name (α := α) meridian)
  if ((formatter.wkt2 = true) ∧ (formatter.omit_greenwich = true)) ∧ (name = "Greenwich") then
    return formatter
  if formatter.esri = true then
    match (Gen.iso19111.wkt.esri_alias (α := α)) meridian.identified "prime_meridian" formatter with
    | some alias =>
      name := alias
    | _ =>
      name := (Gen.iso19111.wkt.morph_name_to_esri (α := α)) name
  let t'2 := Gen.iso19111.wkt.WktFormatter.start_node (α := α) formatter "PRIMEM" ((Gen.iso19111.wkt.node_from_ids (α := α)) meridian.identified.identifiers)
  formatter := t'2
  let t'4 := Gen.iso19111.wkt.WktFormatter.add_quoted (α := α) formatter name
  formatter := t'4
  let longitude := if formatter.prime_meridian_degree = true then (Gen.iso19111.model.Measure.convert_to (α := α) meridian.longitude (Gen.iso19111.model.UnitOfMeasure.degree (α := α))) else meridian.longitude.value
  let t'6 := Gen.iso19111.wkt.WktFormatter.add_number (α := α) formatter longitude
  formatter := t'6
  if formatter.wkt2 = true then
    let axis_unit := (formatter.axis_angular.back?).getD (Gen.iso19111.model.UnitOfMeasure.degree (α := α))
    let omit' := formatter.omit_parameter_unit_if_axis && (Gen.iso19111.model.UnitOfMeasure.same_name (α := α) meridian.longitude.unit axis_unit)
    if ¬ (omit' = true) then
      let t'8 := Gen.iso19111.wkt.WktFormatter.export_unit (α := α) formatter meridian.longitude.unit (some "ANGLEUNIT")
      formatter := t'8
  let t'10 := Gen.iso19111.wkt.WktFormatter.format_ids (α := α) formatter meridian.identified.identifiers
  formatter := t'10
  let t'12 := Gen.iso19111.wkt.WktFormatter.end_node (α := α) formatter
  formatter := t'12
  return formatter

def Gen.iso19111.wkt.export_geocentric {α : Type} [Num α] (crs : (Gen.iso19111.model.GeocentricCRS α)) (formatter : (Gen.iso19111.wkt.WktFormatter α)) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.wkt.WktFormatter α)) := do
  let mut formatter := formatter
  if formatter.esri = true then
    throw (Gen.iso19111.model.FactoryError.Format "a geocentric CRS is not supported in WKT1 Esri")
  let keyword := if formatter.wkt2 = true then "GEODCRS" else "GEOCCS"
  let mut name := crs.identified.name
  if (¬ (formatter.wkt2 = true)) ∧ (crs.identified.deprecated = true) then
    name := name ++ " (deprecated)"
  let t'2 := Gen.iso19111.wkt.WktFormatter.start_node (α := α) formatter keyword ((Gen.iso19111.wkt.node_from_ids (α := α)) crs.identified.identifiers)
  formatter := t'2
  let t'4 := Gen.iso19111.wkt.WktFormatter.add_quoted (α := α) formatter name
  formatter := t'4
  match Option.map (Gen.iso19111.model.Axis.unit' (α := α)) (Rs.getO crs.coordinate_system.axes 0) with
  | some unit =>
    formatter := ({ formatter with axis_angular := formatter.axis_angular.push (Gen.iso19111.model.UnitOfMeasure.degree (α := α)) } : (Gen.iso19111.wkt.WktFormatter α))
  | _ =>
    pure ()
  let t'6 := Gen.iso19111.wkt.export_geodetic_anchor (α := α) crs.datum crs.ensemble formatter
  formatter := t'6
  match (Gen.iso19111.wkt.geodetic_meridian (α := α)) crs.datum crs.ensemble with
  | some meridian =>
    let t'8 := Gen.iso19111.wkt.export_prime_meridian (α := α) meridian formatter
    formatter := t'8
  | _ =>
    pure ()
  let t'9 := formatter.axis_angular.back?
  formatter := ({ formatter with axis_angular := formatter.axis_angular.pop } : (Gen.iso19111.wkt.WktFormatter α))
  if ¬ (formatter.wkt2 = true) then
    match Option.map (Gen.iso19111.model.Axis.unit' (α := α)) (Rs.getO crs.coordinate_system.axes 0) with
    | some unit =>
      let t'11 := Gen.iso19111.wkt.WktFormatter.export_unit (α := α) formatter unit none
      formatter := t'11
    | _ =>
      pure ()
  let previous := formatter.output_axis
  if previous = Gen.iso19111.wkt.OutputAxisRule.Wkt1GdalEpsgStyle then
    formatter := ({ formatter with output_axis := Gen.iso19111.wkt.OutputAxisRule.Yes } : (Gen.iso19111.wkt.WktFormatter α))
  let t'13 := Gen.iso19111.wkt.export_cs (α := α) (Gen.iso19111.model.CoordinateSystem.Cartesian crs.coordinate_system) formatter
  formatter := t'13
  formatter := ({ formatter with output_axis := previous } : (Gen.iso19111.wkt.WktFormatter α))
  let t'15 := Gen.iso19111.wkt.export_extension_proj4 (α := α) crs.identified formatter
  formatter := t'15
  let t'17 := Gen.iso19111.wkt.WktFormatter.base_usage (α := α) formatter crs.identified
  formatter := t'17
  let t'19 := Gen.iso19111.wkt.WktFormatter.end_node (α := α) formatter
  formatter := t'19
  return formatter

def Gen.iso19111.wkt.esri_crs_epsg_old_name {α : Type} [Num α] (identified : (Gen.iso19111.model.Identified α)) (table : String) (nature : String) (db : (Gen.iso19111.factory.DatabaseContext α)) : (Option String) := do
  let t'1 ← Rs.getO identified.identifiers 0
  let identifier := t'1
  let t'2 ← (Gen.iso19111.factory.DatabaseContext.aliases (α := α) db identifier.code_space identifier.code table "EPSG_OLD").toOption
  let old_names := t'2
  let t'3 := old_names
  if ¬ ((t'3.size = 1)) then
    return (← none)
  let old_name := Rs.idx t'3 0
  let t'4 ← (Gen.iso19111.factory.AuthorityFactory.create_objects_from_name (α := α) ((Gen.iso19111.factory.AuthorityFactory.create (α := α)) db "EPSG") old_name #[Gen.iso19111.factory.ObjectType.GeodeticCrs] Gen.iso19111.factory.NameMatch.Exact (0 : Int)).toOption
  let candidates := t'4
  (candidates.findSome? (fun (object : (Gen.iso19111.factory.AuthorityObject α)) => (do
          let Gen.iso19111.factory.AuthorityObject.Crs crs := object
            | return (← none)
          let mut t'6 : (String × (Array Gen.iso19111.model.Identifier)) := default
          match crs with
          | Gen.iso19111.model.Crs.Geographic geographic =>
            let axes := Int.ofNat (Gen.iso19111.model.EllipsoidalCS.axes' (α := α) geographic.coordinate_system).size
            let candidate_nature := if axes = (3 : Int) then "geographic_3D" else "geographic_2D"
            t'6 := (candidate_nature, Gen.iso19111.model.GeographicCRS.identifiers (α := α) geographic)
          | Gen.iso19111.model.Crs.Geodetic geodetic =>
            let candidate_nature := if (match geodetic with | Gen.iso19111.model.GeodeticCRS.Geocentric _ => true | _ => false) = true then "geocentric" else "geographic_2D"
            t'6 := (candidate_nature, Gen.iso19111.model.GeodeticCRS.identifiers (α := α) geodetic)
          | _ =>
            return (← none)
          let (candidate_nature, identifiers) := t'6
          if candidate_nature ≠ nature then
            return (← none)
          let t'10 ← Rs.getO identifiers 0
          let first := t'10
          let t'11 ← (Gen.iso19111.factory.DatabaseContext.aliases (α := α) db first.code_space first.code table "ESRI").toOption
          let aliases := t'11
          let t'12 := aliases
          if ¬ ((t'12.size = 1)) then
            return (← none)
          let alias := Rs.idx t'12 0
          some alias)))

def Gen.iso19111.wkt.esri_geographic_name {α : Type} [Num α] (identified : (Gen.iso19111.model.Identified α)) (axis_count : Int) (formatter : (Gen.iso19111.wkt.WktFormatter α)) : String := Id.run do
  if identified.name = "WGS 84" then
    if axis_count = (3 : Int) then
      return "WGS_1984_3D"
    else
      return "GCS_WGS_1984"
  let table := if axis_count = (3 : Int) then "geographic_3D_crs" else "geodetic_crs"
  match (Gen.iso19111.wkt.esri_alias (α := α)) identified table formatter with
  | some alias =>
    return alias
  | _ =>
    pure ()
  if ((Gen.iso19111.wkt.esri_official_name (α := α)) identified.name table formatter) = true then
    return identified.name
  let nature := if axis_count = (3 : Int) then "geographic_3D" else "geographic_2D"
  match formatter.db.bind (fun (db : (Gen.iso19111.factory.DatabaseContext α)) => (Gen.iso19111.wkt.esri_crs_epsg_old_name (α := α)) identified table nature db) with
  | some name =>
    return name
  | _ =>
    pure ()
  let mut name := (Gen.iso19111.wkt.morph_name_to_esri (α := α)) identified.name
  if ¬ ((Rs.startsWith name (Rs.pStr "GCS_")) = true) then
    name := Rs.sliceStr name 0 (0 : Int) ++ "GCS_" ++ Rs.sliceStr name (0 : Int) (Rs.slen name)
  return name

def Gen.iso19111.wkt.export_esri_type_2002_by_name {α : Type} [Num α] (datum : (Gen.iso19111.model.VerticalReferenceFrame α)) (formatter : (Gen.iso19111.wkt.WktFormatter α)) : (Bool × (Gen.iso19111.wkt.WktFormatter α)) := Id.run do
  let mut formatter := formatter
  let some db := formatter.db
    | return (false, formatter)
  let .ok found := Gen.iso19111.factory.AuthorityFactory.create_geodetic_datums_by_name (α := α) ((Gen.iso19111.factory.AuthorityFactory.create (α := α)) db "EPSG") (Gen.iso19111.model.VerticalReferenceFrame.name (α := α) datum)
    | return (false, formatter)
  let some geodetic := Rs.getO found 0
    | return (false, formatter)
  let t'3 := Gen.iso19111.wkt.export_geodetic_datum (α := α) geodetic formatter
  formatter := t'3
  return (true, formatter)

def Gen.iso19111.wkt.export_esri_type_2002_datum {α : Type} [Num α] (datum : (Gen.iso19111.model.VerticalReferenceFrame α)) (formatter : (Gen.iso19111.wkt.WktFormatter α)) : (Bool × (Gen.iso19111.wkt.WktFormatter α)) := Id.run do
  let mut formatter := formatter
  let some code := Option.map (Gen.iso19111.model.Identifier.code' (α := α)) (Rs.getO (Gen.iso19111.model.VerticalReferenceFrame.identifiers (α := α) datum) 0)
    | return (false, formatter)
  let some rest := Rs.stripPrefix code (Rs.pStr "from_geogdatum_")
    | return (false, formatter)
  let some (authority, geodetic_code) := Rs.rsplitOnce rest (Rs.pChar '_')
    | return (false, formatter)
  let some db := formatter.db
    | return (false, formatter)
  match Gen.iso19111.factory.AuthorityFactory.create_geodetic_datum (α := α) ((Gen.iso19111.factory.AuthorityFactory.create (α := α)) db authority) geodetic_code with
  | .ok geodetic =>
    let t'3 := Gen.iso19111.wkt.export_geodetic_datum (α := α) geodetic formatter
    formatter := t'3
    return (true, formatter)
  | _ =>
    pure ()
  return (false, formatter)

def Gen.iso19111.wkt.export_vertical_datum {α : Type} [Num α] (datum : (Gen.iso19111.model.VerticalReferenceFrame α)) (formatter : (Gen.iso19111.wkt.WktFormatter α)) : (Gen.iso19111.wkt.WktFormatter α) := Id.run do
  let mut formatter := formatter
  if (formatter.wkt2 = true) ∧ (formatter.keywords_2019 = true) then
    match datum.frame_epoch with
    | some epoch =>
      let t'3 := Gen.iso19111.wkt.WktFormatter.start_node (α := α) formatter "DYNAMIC" Gen.iso19111.wkt.NodeId.Absent
      formatter := t'3
      let t'5 := Gen.iso19111.wkt.WktFormatter.start_node (α := α) formatter "FRAMEEPOCH" Gen.iso19111.wkt.NodeId.Absent
      formatter := t'5
      let t'7 := Gen.iso19111.wkt.WktFormatter.add_number (α := α) formatter epoch
      formatter := t'7
      let t'9 := Gen.iso19111.wkt.WktFormatter.end_node (α := α) formatter
      formatter := t'9
      match datum.deformation_model with
      | some model =>
        if ¬ (model.isEmpty = true) then
          let t'12 := Gen.iso19111.wkt.WktFormatter.start_node (α := α) formatter "MODEL" Gen.iso19111.wkt.NodeId.Absent
          formatter := t'12
          let t'14 := Gen.iso19111.wkt.WktFormatter.add_quoted (α := α) formatter model
          formatter := t'14
          let t'16 := Gen.iso19111.wkt.WktFormatter.end_node (α := α) formatter
          formatter := t'16
      | _ =>
        pure ()
      let t'19 := Gen.iso19111.wkt.WktFormatter.end_node (α := α) formatter
      formatter := t'19
    | _ =>
      pure ()
  let keyword := if (formatter.wkt2 = true) ∨ (formatter.esri = true) then "VDATUM" else "VERT_DATUM"
  let mut name := if datum.identified.name.isEmpty = true then "unnamed" else datum.identified.name
  if (¬ (formatter.wkt2 = true)) ∧ (formatter.esri = true) then
    match (Gen.iso19111.wkt.esri_alias (α := α)) datum.identified "vertical_datum" formatter with
    | some alias =>
      name := alias
    | _ =>
      name := (Gen.iso19111.wkt.morph_name_to_esri (α := α)) name
  let t'22 := Gen.iso19111.wkt.WktFormatter.start_node (α := α) formatter keyword ((Gen.iso19111.wkt.node_from_ids (α := α)) datum.identified.identifiers)
  formatter := t'22
  let t'24 := Gen.iso19111.wkt.WktFormatter.add_quoted (α := α) formatter name
  formatter := t'24
  if formatter.wkt2 = true then
    match datum.identified.anchor with
    | some anchor =>
      let t'27 := Gen.iso19111.wkt.WktFormatter.start_node (α := α) formatter "ANCHOR" Gen.iso19111.wkt.NodeId.Absent
      formatter := t'27
      let t'29 := Gen.iso19111.wkt.WktFormatter.add_quoted (α := α) formatter anchor
      formatter := t'29
      let t'31 := Gen.iso19111.wkt.WktFormatter.end_node (α := α) formatter
      formatter := t'31
    | _ =>
      pure ()
    if formatter.keywords_2019 = true then
      match datum.identified.anchor_epoch with
      | some epoch =>
        let t'35 := Gen.iso19111.wkt.WktFormatter.start_node (α := α) formatter "ANCHOREPOCH" Gen.iso19111.wkt.NodeId.Absent
        formatter := t'35
        let t'37 := Gen.iso19111.wkt.WktFormatter.add_number (α := α) formatter epoch
        formatter := t'37
        let t'39 := Gen.iso19111.wkt.WktFormatter.end_node (α := α) formatter
        formatter := t'39
      | _ =>
        pure ()
  else
    if ¬ (formatter.esri = true) then
      let t'42 := Gen.iso19111.wkt.WktFormatter.add_raw (α := α) formatter datum.wkt1_type
      formatter := t'42
      match formatter.vdatum_grid with
      | some grid =>
        let t'45 := Gen.iso19111.wkt.WktFormatter.start_node (α := α) formatter "EXTENSION" Gen.iso19111.wkt.NodeId.Absent
        formatter := t'45
        let t'47 := Gen.iso19111.wkt.WktFormatter.add_quoted (α := α) formatter "PROJ4_GRIDS"
        formatter := t'47
        let t'49 := Gen.iso19111.wkt.WktFormatter.add_quoted (α := α) formatter grid
        formatter := t'49
        let t'51 := Gen.iso19111.wkt.WktFormatter.end_node (α := α) formatter
        formatter := t'51
      | _ =>
        pure ()
  let t'54 := Gen.iso19111.wkt.WktFormatter.format_ids (α := α) formatter datum.identified.identifiers
  formatter := t'54
  let t'56 := Gen.iso19111.wkt.WktFormatter.end_node (α := α) formatter
  formatter := t'56
  return formatter

def Gen.iso19111.wkt.export_vertical_ensemble {α : Type} [Num α] (ensemble : (Gen.iso19111.model.DatumEnsemble α)) (formatter : (Gen.iso19111.wkt.WktFormatter α)) : (Gen.iso19111.wkt.WktFormatter α) := Id.run do
  let mut formatter := formatter
  if (¬ (formatter.wkt2 = true)) ∨ (¬ (formatter.keywords_2019 = true)) then
    let name := ((Gen.iso19111.model.ensemble_name_as_datum (α := α)) (Gen.iso19111.model.DatumEnsemble.name (α := α) ensemble)).getD (Gen.iso19111.model.DatumEnsemble.name (α := α) ensemble)
    let mut identified := ensemble.identified
    identified := ({ identified with name := name } : (Gen.iso19111.model.Identified α))
    let datum := ({ realization_method := none, identified := identified, wkt1_type := "2005", frame_epoch := none, deformation_model := none } : (Gen.iso19111.model.VerticalReferenceFrame α))
    let t'2 := Gen.iso19111.wkt.export_vertical_datum (α := α) datum formatter
    formatter := t'2
  else
    let t'4 := Gen.iso19111.wkt.export_ensemble (α := α) ensemble formatter
    formatter := t'4
  return formatter

def Gen.iso19111.wkt.export_vertical {α : Type} [Num α] (crs : (Gen.iso19111.model.VerticalCRS α)) (formatter : (Gen.iso19111.wkt.WktFormatter α)) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.wkt.WktFormatter α)) := do
  let mut formatter := formatter
  let keyword := if formatter.wkt2 = true then "VERTCRS" else (if formatter.esri = true then "VERTCS" else "VERT_CS")
  let mut name := crs.identified.name
  if formatter.esri = true then
    match (Gen.iso19111.wkt.esri_alias (α := α)) crs.identified "vertical_crs" formatter with
    | some alias =>
      name := alias
    | _ =>
      if ¬ (((Gen.iso19111.wkt.esri_official_name (α := α)) name "vertical_crs" formatter) = true) then
        name := (Gen.iso19111.wkt.morph_name_to_esri (α := α)) name
  let t'2 := Gen.iso19111.wkt.WktFormatter.start_node (α := α) formatter keyword ((Gen.iso19111.wkt.node_from_ids (α := α)) crs.identified.identifiers)
  formatter := t'2
  let t'4 := Gen.iso19111.wkt.WktFormatter.add_quoted (α := α) formatter name
  formatter := t'4
  match crs.datum with
  | some datum =>
    let mut t'6 : Bool := formatter.esri && (decide (datum.wkt1_type = "2002"))
    if t'6 then
      let (t'7, t'8) := Gen.iso19111.wkt.export_esri_type_2002_datum (α := α) datum formatter
      formatter := t'8
      let mut t'9 : Bool := t'7
      if ¬ t'9 then
        let (t'10, t'11) := Gen.iso19111.wkt.export_esri_type_2002_by_name (α := α) datum formatter
        formatter := t'11
        t'9 := t'10
      t'6 := t'9
    if ¬ (t'6 = true) then
      let t'13 := Gen.iso19111.wkt.export_vertical_datum (α := α) datum formatter
      formatter := t'13
  | _ =>
    match crs.ensemble with
    | some ensemble =>
      let t'17 := Gen.iso19111.wkt.export_vertical_ensemble (α := α) ensemble formatter
      formatter := t'17
    | _ =>
      pure ()
  if formatter.esri = true then
    let t'20 := Gen.iso19111.wkt.WktFormatter.start_node (α := α) formatter "PARAMETER" Gen.iso19111.wkt.NodeId.Absent
    formatter := t'20
    let t'22 := Gen.iso19111.wkt.WktFormatter.add_quoted (α := α) formatter "Vertical_Shift"
    formatter := t'22
    let t'24 := Gen.iso19111.wkt.WktFormatter.add_number (α := α) formatter (0.0 : α)
    formatter := t'24
    let t'26 := Gen.iso19111.wkt.WktFormatter.end_node (α := α) formatter
    formatter := t'26
    let t'28 := Gen.iso19111.wkt.WktFormatter.start_node (α := α) formatter "PARAMETER" Gen.iso19111.wkt.NodeId.Absent
    formatter := t'28
    let t'30 := Gen.iso19111.wkt.WktFormatter.add_quoted (α := α) formatter "Direction"
    formatter := t'30
    let up := decide ((Gen.iso19111.model.Axis.direction' (α := α) crs.coordinate_system.axis) = "up")
    let t'32 := Gen.iso19111.wkt.WktFormatter.add_number (α := α) formatter (if up = true then (1.0 : α) else (-1.0 : α))
    formatter := t'32
    let t'34 := Gen.iso19111.wkt.WktFormatter.end_node (α := α) formatter
    formatter := t'34
  if ¬ (formatter.wkt2 = true) then
    let t'36 := Gen.iso19111.wkt.WktFormatter.export_unit (α := α) formatter (Gen.iso19111.model.Axis.unit' (α := α) crs.coordinate_system.axis) none
    formatter := t'36
  let previous := formatter.output_axis
  if previous = Gen.iso19111.wkt.OutputAxisRule.Wkt1GdalEpsgStyle then
    formatter := ({ formatter with output_axis := Gen.iso19111.wkt.OutputAxisRule.Yes } : (Gen.iso19111.wkt.WktFormatter α))
  let t'38 := Gen.iso19111.wkt.export_cs (α := α) (Gen.iso19111.model.CoordinateSystem.Vertical crs.coordinate_system) formatter
  formatter := t'38
  formatter := ({ formatter with output_axis := previous } : (Gen.iso19111.wkt.WktFormatter α))
  if (formatter.wkt2 = true) ∧ (formatter.keywords_2019 = true) then
    for model in crs.geoid_models do
      let t'40 := Gen.iso19111.wkt.WktFormatter.start_node (α := α) formatter "GEOIDMODEL" Gen.iso19111.wkt.NodeId.Absent
      formatter := t'40
      let t'42 := Gen.iso19111.wkt.WktFormatter.add_quoted (α := α) formatter model.name
      formatter := t'42
      let t'44 := Gen.iso19111.wkt.WktFormatter.format_ids (α := α) formatter model.identifiers
      formatter := t'44
      let t'46 := Gen.iso19111.wkt.WktFormatter.end_node (α := α) formatter
      formatter := t'46
  let t'48 := Gen.iso19111.wkt.WktFormatter.base_usage (α := α) formatter crs.identified
  formatter := t'48
  let t'50 := Gen.iso19111.wkt.WktFormatter.end_node (α := α) formatter
  formatter := t'50
  return formatter

def Gen.iso19111.wkt.esri_ellipsoidal_vertical {α : Type} [Num α] (datum : (Option (Gen.iso19111.model.GeodeticReferenceFrame α))) (formatter : (Gen.iso19111.wkt.WktFormatter α)) : (Option (Gen.iso19111.model.VerticalCRS α)) := do
  let t'1 ← formatter.db
  let db := t'1
  let t'2 ← datum
  let datum'3 := t'2
  let t'4 ← ((Gen.iso19111.model.GeodeticReferenceFrame.identifiers (α := α) datum'3).find? (fun (identifier : Gen.iso19111.model.Identifier) => Rs.eqIgnoreCase identifier.code_space "EPSG")).or (Rs.getO (Gen.iso19111.model.GeodeticReferenceFrame.identifiers (α := α) datum'3) 0)
  let identifier := t'4
  let t'5 ← Gen.iso19111.factory.DatabaseContext.esri_vertical_code_for_geodetic (α := α) db (Gen.iso19111.model.Identifier.code_space' (α := α) identifier) (Gen.iso19111.model.Identifier.code' (α := α) identifier)
  let code := t'5
  (Gen.iso19111.factory.AuthorityFactory.create_vertical_crs (α := α) ((Gen.iso19111.factory.AuthorityFactory.create (α := α)) db "ESRI") code).toOption

partial def Gen.iso19111.wkt.WktFormatter.ingest_node {α : Type} [Num α] (self : (Gen.iso19111.wkt.WktFormatter α)) (node : Gen.iso19111.wkt_import.WktNode) : (Gen.iso19111.wkt.WktFormatter α) := Id.run do
  let mut self := self
  let t'2 := Gen.iso19111.wkt.WktFormatter.start_node (α := α) self (Gen.iso19111.wkt_import.WktNode.value' (α := α) node) Gen.iso19111.wkt.NodeId.Absent
  self := t'2
  for child in Gen.iso19111.wkt_import.WktNode.children' (α := α) node do
    if (Gen.iso19111.wkt_import.WktNode.children' (α := α) child).isEmpty = true then
      let t'4 := Gen.iso19111.wkt.WktFormatter.add_raw (α := α) self (Gen.iso19111.wkt_import.WktNode.to_wkt (α := α) child)
      self := t'4
    else
      let t'6 := Gen.iso19111.wkt.WktFormatter.ingest_node (α := α) self child
      self := t'6
  let t'8 := Gen.iso19111.wkt.WktFormatter.end_node (α := α) self
  self := t'8
  return self

def Gen.iso19111.wkt.esri_registered_name {α : Type} [Num α] (identified : (Gen.iso19111.model.Identified α)) (formatter : (Gen.iso19111.wkt.WktFormatter α)) : (Option String) :=
  (((Gen.iso19111.wkt.esri_alias (α := α)) identified "projected_crs" formatter).or (do
          let t'1 ← formatter.db
          Option.map (fun (_ : String) => identified.name) (Gen.iso19111.factory.DatabaseContext.single_esri_projected_code (α := α) t'1 identified.name)))

def Gen.iso19111.wkt.esri_projected_name {α : Type} [Num α] (identified : (Gen.iso19111.model.Identified α)) (formatter : (Gen.iso19111.wkt.WktFormatter α)) : String :=
  ((Gen.iso19111.wkt.esri_registered_name (α := α)) identified formatter).getD ((Gen.iso19111.wkt.morph_name_to_esri (α := α)) identified.name)

def Gen.iso19111.wkt.export_base_datum {α : Type} [Num α] (crs : (Gen.iso19111.model.GeodeticCRS α)) (formatter : (Gen.iso19111.wkt.WktFormatter α)) : (Gen.iso19111.wkt.WktFormatter α) := Id.run do
  let mut formatter := formatter
  let t'2 := Gen.iso19111.wkt.export_geodetic_anchor (α := α) (Gen.iso19111.model.GeodeticCRS.datum (α := α) crs) (Gen.iso19111.model.GeodeticCRS.datum_ensemble (α := α) crs) formatter
  formatter := t'2
  return formatter

def Gen.iso19111.wkt.export_spherical {α : Type} [Num α] (identified : (Gen.iso19111.model.Identified α)) (datum : (Option (Gen.iso19111.model.GeodeticReferenceFrame α))) (ensemble : (Option (Gen.iso19111.model.DatumEnsemble α))) (cs : (Gen.iso19111.model.SphericalCS α)) (formatter : (Gen.iso19111.wkt.WktFormatter α)) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.wkt.WktFormatter α)) := do
  let mut formatter := formatter
  let keyword := if formatter.wkt2 = true then "GEODCRS" else "GEOGCS"
  let t'2 := Gen.iso19111.wkt.WktFormatter.start_node (α := α) formatter keyword ((Gen.iso19111.wkt.node_from_ids (α := α)) identified.identifiers)
  formatter := t'2
  let t'4 := Gen.iso19111.wkt.WktFormatter.add_quoted (α := α) formatter identified.name
  formatter := t'4
  let t'6 := Gen.iso19111.wkt.export_geodetic_anchor (α := α) datum ensemble formatter
  formatter := t'6
  match (Gen.iso19111.wkt.geodetic_meridian (α := α)) datum ensemble with
  | some meridian =>
    let t'8 := Gen.iso19111.wkt.export_prime_meridian (α := α) meridian formatter
    formatter := t'8
  | _ =>
    pure ()
  let t'10 := Gen.iso19111.wkt.export_cs (α := α) (Gen.iso19111.model.CoordinateSystem.Spherical cs) formatter
  formatter := t'10
  let t'12 := Gen.iso19111.wkt.WktFormatter.base_usage (α := α) formatter identified
  formatter := t'12
  let t'14 := Gen.iso19111.wkt.WktFormatter.end_node (α := α) formatter
  formatter := t'14
  return formatter

def Gen.iso19111.wkt.projected_proj4_extension {α : Type} [Num α] (crs : (Gen.iso19111.model.ProjectedCRS α)) : (Option String) := do
  let approx := match crs.conversion.identified.proj_method_override with | some ("tmerc approx") | some ("utm approx") => true | _ => false
  if (crs.identified.extension_proj4.isNone = true) ∧ (¬ (approx = true)) then
    return (← none)
  let t'1 ← (Gen.iso19111.model.ProjectedCRS.export_to_proj_string (α := α) crs).toOption
  let text := t'1
  some (Rs.replace text (Rs.pStr " +type=crs") "")

def Gen.iso19111.wkt.WktFormatter.create {α : Type} [Num α] (convention : Gen.iso19111.wkt.WktConvention) : (Gen.iso19111.wkt.WktFormatter α) :=
  (let (wkt2, keywords_2019, omissions) := match convention with | Gen.iso19111.wkt.WktConvention.Wkt2_2015 => (true, false, false) | Gen.iso19111.wkt.WktConvention.Wkt2_2015Simplified => (true, false, true) | Gen.iso19111.wkt.WktConvention.Wkt2_2019 => (true, true, false) | Gen.iso19111.wkt.WktConvention.Wkt2_2019Simplified => (true, true, true) | Gen.iso19111.wkt.WktConvention.Wkt1Gdal | Gen.iso19111.wkt.WktConvention.Wkt1Esri => (false, false, false); let esri := decide (convention = Gen.iso19111.wkt.WktConvention.Wkt1Esri); ({ convention := convention, wkt2 := wkt2, keywords_2019 := keywords_2019, esri := esri, multi_line := !esri, strict := true, indent_width := (4 : Int), id_on_top_only := omissions, output_axis_order := wkt2 && (!omissions), omit_greenwich := omissions, omit_ellipsoid_metre := omissions, omit_parameter_unit_if_axis := omissions, force_unit_keyword := omissions || (!wkt2), cs_unit_once := omissions, prime_meridian_degree := !wkt2, output_axis := match convention with | Gen.iso19111.wkt.WktConvention.Wkt1Gdal => Gen.iso19111.wkt.OutputAxisRule.Wkt1GdalEpsgStyle | Gen.iso19111.wkt.WktConvention.Wkt1Esri => Gen.iso19111.wkt.OutputAxisRule.No | _ => Gen.iso19111.wkt.OutputAxisRule.Yes, allow_ellipsoidal_height := false, allow_linunit := esri, towgs84 := none, vdatum_grid := none, hdatum_grid := none, compound_geog_name := none, result := "", indent_level := (0 : Int), stack_has_child := #[], stack_has_id := #[false], stack_empty := #[], output_id := #[true], output_unit := #[true], axis_linear := #[Gen.iso19111.model.UnitOfMeasure.metre (α := α)], axis_angular := #[Gen.iso19111.model.UnitOfMeasure.degree (α := α)], abridged := false, use_deriving_conversion := false, usage_disabled := (0 : Int), db := none } : (Gen.iso19111.wkt.WktFormatter α)))

def Gen.iso19111.wkt.WktFormatter.with_database {α : Type} [Num α] (self : (Gen.iso19111.wkt.WktFormatter α)) (db : (Gen.iso19111.factory.DatabaseContext α)) : (Gen.iso19111.wkt.WktFormatter α) := Id.run do
  let mut self := self
  self := ({ self with db := some db } : (Gen.iso19111.wkt.WktFormatter α))
  return self

def Gen.iso19111.wkt.export_datum_standalone {α : Type} [Num α] (datum : (Gen.iso19111.model.GeodeticReferenceFrame α)) (formatter : (Gen.iso19111.wkt.WktFormatter α)) : (Except Gen.iso19111.model.FactoryError (String × (Gen.iso19111.wkt.WktFormatter α))) := do
  let mut formatter := formatter
  let t'2 := Gen.iso19111.wkt.export_geodetic_datum (α := α) datum formatter
  formatter := t'2
  if (Gen.iso19111.model.PrimeMeridian.name (α := α) datum.prime_meridian) ≠ "Greenwich" then
    let t'4 := Gen.iso19111.wkt.export_prime_meridian (α := α) datum.prime_meridian formatter
    formatter := t'4
  let t'5 := formatter.result
  formatter := ({ formatter with result := default } : (Gen.iso19111.wkt.WktFormatter α))
  return (t'5, formatter)

def Gen.iso19111.wkt.WktFormatter.convention' {α : Type} [Num α] (self : (Gen.iso19111.wkt.WktFormatter α)) : Gen.iso19111.wkt.WktConvention :=
  self.convention

def Gen.iso19111.wkt.WktFormatter.hide_identifiers {α : Type} [Num α] (self : (Gen.iso19111.wkt.WktFormatter α)) : (Except Gen.iso19111.model.FactoryError ((Gen.iso19111.wkt.WktFormatter α) × (Gen.iso19111.wkt.WktFormatter α))) := do
  let mut self := self
  if self.indent_level ≠ (0 : Int) then
    throw (Gen.iso19111.model.FactoryError.Invalid "setOutputId() shall only be called when the stack state is empty")
  let t'2 := (0 : Int)
  if 0 ≤ t'2 ∧ t'2 < Int.ofNat self.output_id.size then
    let t'5 := t'2
    self := ({ self with output_id := Rs.setIdx self.output_id t'5 false } : (Gen.iso19111.wkt.WktFormatter α))
  return (self, self)

def Gen.iso19111.wkt.WktFormatter.set_ellipsoidal_height {α : Type} [Num α] (self : (Gen.iso19111.wkt.WktFormatter α)) (policy : Gen.iso19111.wkt.EllipsoidalHeightPolicy) : ((Gen.iso19111.wkt.WktFormatter α) × (Gen.iso19111.wkt.WktFormatter α)) := Id.run do
  let mut self := self
  self := ({ self with allow_ellipsoidal_height := decide (policy = Gen.iso19111.wkt.EllipsoidalHeightPolicy.AllowAsVertical) } : (Gen.iso19111.wkt.WktFormatter α))
  return (self, self)

def Gen.iso19111.wkt.WktFormatter.set_indentation_width {α : Type} [Num α] (self : (Gen.iso19111.wkt.WktFormatter α)) (width : Int) : ((Gen.iso19111.wkt.WktFormatter α) × (Gen.iso19111.wkt.WktFormatter α)) := Id.run do
  let mut self := self
  self := ({ self with indent_width := width } : (Gen.iso19111.wkt.WktFormatter α))
  return (self, self)

def Gen.iso19111.wkt.WktFormatter.set_lines {α : Type} [Num α] (self : (Gen.iso19111.wkt.WktFormatter α)) (lines : Gen.iso19111.wkt.WktLines) : ((Gen.iso19111.wkt.WktFormatter α) × (Gen.iso19111.wkt.WktFormatter α)) := Id.run do
  let mut self := self
  self := ({ self with multi_line := decide (lines = Gen.iso19111.wkt.WktLines.Multi) } : (Gen.iso19111.wkt.WktFormatter α))
  return (self, self)

def Gen.iso19111.wkt.WktFormatter.set_linunit {α : Type} [Num α] (self : (Gen.iso19111.wkt.WktFormatter α)) (policy : Gen.iso19111.wkt.LinunitPolicy) : ((Gen.iso19111.wkt.WktFormatter α) × (Gen.iso19111.wkt.WktFormatter α)) := Id.run do
  let mut self := self
  self := ({ self with allow_linunit := decide (policy = Gen.iso19111.wkt.LinunitPolicy.Allow) } : (Gen.iso19111.wkt.WktFormatter α))
  return (self, self)

def Gen.iso19111.wkt.WktFormatter.set_output_axis {α : Type} [Num α] (self : (Gen.iso19111.wkt.WktFormatter α)) (rule : Gen.iso19111.wkt.OutputAxisRule) : ((Gen.iso19111.wkt.WktFormatter α) × (Gen.iso19111.wkt.WktFormatter α)) := Id.run do
  let mut self := self
  self := ({ self with output_axis := rule } : (Gen.iso19111.wkt.WktFormatter α))
  return (self, self)

def Gen.iso19111.wkt.WktFormatter.set_strictness {α : Type} [Num α] (self : (Gen.iso19111.wkt.WktFormatter α)) (strictness : Gen.iso19111.wkt.WktStrictness) : ((Gen.iso19111.wkt.WktFormatter α) × (Gen.iso19111.wkt.WktFormatter α)) := Id.run do
  let mut self := self
  self := ({ self with strict := decide (strictness = Gen.iso19111.wkt.WktStrictness.Strict) } : (Gen.iso19111.wkt.WktFormatter α))
  return (self, self)

def Gen.iso19111.wkt.WktFormatter.simul_cur_node_has_id {α : Type} [Num α] (self : (Gen.iso19111.wkt.WktFormatter α)) : ((Gen.iso19111.wkt.WktFormatter α) × (Gen.iso19111.wkt.WktFormatter α)) := Id.run do
  let mut self := self
  let t'2 := Int.ofNat self.stack_has_id.size - 1
  if 0 ≤ t'2 ∧ t'2 < Int.ofNat self.stack_has_id.size then
    let t'5 := t'2
    self := ({ self with stack_has_id := Rs.setIdx self.stack_has_id t'5 true } : (Gen.iso19111.wkt.WktFormatter α))
  return (self, self)

def Gen.iso19111.wkt.WktFormatter.to_wkt {α : Type} [Num α] (self : (Gen.iso19111.wkt.WktFormatter α)) : String :=
  self.result

end ProjModel
