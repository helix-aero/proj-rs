-- Written by formal/extract from src/iso19111/buildop.rs. Do not edit.
import ProjModel.World

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.iso19111.buildop.canonical {α : Type} [Num α] (name : String) : String :=
  String.ofList (((Rs.chars name).filter (fun (ch : Char) => !(decide ((ch = ' ') ∨ (ch = '_') ∨ (ch = '-') ∨ (ch = '/') ∨ (ch = '{') ∨ (ch = '}'))))).flatMap (fun (ch : Char) => #[Rs.lowerU ch])).toList

@[nospecialize] def Gen.iso19111.buildop.names_match {α : Type} [Num α] (left : String) (right : String) : Bool :=
  decide (((Gen.iso19111.buildop.canonical (α := α)) left) = ((Gen.iso19111.buildop.canonical (α := α)) right))

structure Gen.iso19111.buildop.OpProps where
  name : (Option String)
  code_space : (Option String)
  code : (Option String)
  remarks : String
deriving Inhabited, Repr, DecidableEq

@[nospecialize] def Gen.iso19111.buildop.OpProps.new {α : Type} [Num α] : Gen.iso19111.buildop.OpProps :=
  (default : Gen.iso19111.buildop.OpProps)

@[nospecialize] def Gen.iso19111.buildop.inverse_code_space {α : Type} [Num α] (code_space : String) : String :=
  match (Rs.stripPrefix code_space (Rs.pStr "INVERSE(")).bind (fun (rest : String) => Rs.stripSuffix rest (Rs.pChar ')')) with | some authority => authority | none => "INVERSE(" ++ code_space ++ ")"

inductive Gen.iso19111.buildop.AxisOrderReversal where
  | TwoD
  | Geographic3d
deriving Inhabited, Repr, DecidableEq
def Gen.iso19111.buildop.AxisOrderReversal.toIdx : Gen.iso19111.buildop.AxisOrderReversal → Int
  | .TwoD => 0
  | .Geographic3d => 1

@[nospecialize] def Gen.iso19111.buildop.OpProps.name' {α : Type} [Num α] (self : Gen.iso19111.buildop.OpProps) (name : String) : Gen.iso19111.buildop.OpProps := Id.run do
  let mut self := self
  self := ({ self with name := some name } : Gen.iso19111.buildop.OpProps)
  return self

@[nospecialize] def Gen.iso19111.buildop.OpProps.identifier {α : Type} [Num α] (self : Gen.iso19111.buildop.OpProps) (code_space : String) (code : String) : Gen.iso19111.buildop.OpProps := Id.run do
  let mut self := self
  self := ({ self with code_space := some code_space } : Gen.iso19111.buildop.OpProps)
  self := ({ self with code := some code } : Gen.iso19111.buildop.OpProps)
  return self

inductive Gen.iso19111.buildop.ProjBasedDirection where
  | Forward
  | Inverse
deriving Inhabited, Repr, DecidableEq
def Gen.iso19111.buildop.ProjBasedDirection.toIdx : Gen.iso19111.buildop.ProjBasedDirection → Int
  | .Forward => 0
  | .Inverse => 1

inductive Gen.iso19111.buildop.UtmHemisphere where
  | North
  | South
deriving Inhabited, Repr, DecidableEq
def Gen.iso19111.buildop.UtmHemisphere.toIdx : Gen.iso19111.buildop.UtmHemisphere → Int
  | .North => 0
  | .South => 1

@[nospecialize] def Gen.iso19111.buildop.push_aux {α : Type} [Num α] (parts : (Array String)) (aux : String) : (Array String) := Id.run do
  let mut parts := parts
  match Rs.splitOnce aux (Rs.pChar '=') with
  | some (key, value) =>
    parts := parts.push ("+" ++ key ++ "=" ++ value)
  | _ =>
    parts := parts.push ("+" ++ aux)
  return parts

@[nospecialize] def Gen.iso19111.buildop.EQUIVALENT_PARAMETERS {α : Type} [Num α] : (Array (Array String)) :=
  #[#["latitude_of_point_1", "Latitude_Of_1st_Point"], #["longitude_of_point_1", "Longitude_Of_1st_Point"], #["latitude_of_point_2", "Latitude_Of_2nd_Point"], #["longitude_of_point_2", "Longitude_Of_2nd_Point"], #["satellite_height", "height"], #["False easting", "Easting at false origin", "Easting at projection centre"],
    #["False northing", "Northing at false origin", "Northing at projection centre"], #["Scale factor at natural origin", "scale_factor", "Scale factor on initial line", "Scale factor at projection centre", "Scale factor on pseudo standard parallel"], #["latitude_of_origin", "latitude_of_center", "Latitude of natural origin", "Latitude of false origin", "Latitude of projection centre", "Central_Parallel"], #["central_meridian", "longitude_of_center", "Longitude of natural origin", "Longitude of false origin", "Longitude of projection centre", "Longitude of origin"], #["Azimuth at projection centre", "Azimuth of initial line"], #["pseudo_standard_parallel_1", "standard_parallel_1"]]

@[nospecialize] def Gen.iso19111.buildop.are_equivalent_parameters {α : Type} [Num α] (left : String) (right : String) : Bool :=
  (let (left'1, right'2) := ((Gen.iso19111.buildop.canonical (α := α)) left, (Gen.iso19111.buildop.canonical (α := α)) right); (decide (left'1 ≠ right'2)) && ((Gen.iso19111.buildop.EQUIVALENT_PARAMETERS (α := α) : (Array (Array String))).any (fun (group : (Array String)) => (let has := fun (name : String) => group.any (fun (entry : String) => decide (((Gen.iso19111.buildop.canonical (α := α)) entry) = name)); (has left'1) && (has right'2)))))

@[nospecialize] def Gen.iso19111.buildop.pipeline_requires_input_time {α : Type} [Num α] (text : String) : Bool := Id.run do
  for step in Rs.split text (Rs.pStr " +step ") do
    let words := Rs.words step
    let has := fun (word : String) => words.any (fun (candidate : String) => Rs.startsWith candidate (Rs.pStr word))
    let inverted := words.contains "+inv"
    if ((words.contains "+proj=set") = true) ∧ (¬ (inverted = true)) then
      if (has "+v_4=") = true then
        return false
    else
      if ((words.contains "+proj=helmert") = true) ∨ ((words.contains "+proj=deformation") = true) then
        if (has "+t_epoch=") = true then
          return true
      else
        if (words.contains "+proj=defmodel") = true then
          return true
  return false

@[nospecialize] def Gen.iso19111.buildop.OpProps.remarks' {α : Type} [Num α] (self : Gen.iso19111.buildop.OpProps) (remarks : String) : Gen.iso19111.buildop.OpProps := Id.run do
  let mut self := self
  self := ({ self with remarks := remarks } : Gen.iso19111.buildop.OpProps)
  return self

@[nospecialize] def Gen.iso19111.buildop.US_GTX_METHOD {α : Type} [Num α] : Int :=
  (9665 : Int)

end ProjModel
