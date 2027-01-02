-- Written by formal/extract from src/proj_info.rs. Do not edit.
import ProjModel.World

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.proj_info.PROJ_DATUMS {α : Type} [Num α] : (Array (String × String × String)) :=
  #[("WGS84", "towgs84=0,0,0", "WGS84"), ("GGRS87", "towgs84=-199.87,74.79,246.62", "GRS80"), ("NAD83", "towgs84=0,0,0", "GRS80"), ("NAD27", "nadgrids=@conus,@alaska,@ntv2_0.gsb,@ntv1_can.dat", "clrk66"), ("potsdam", "nadgrids=@BETA2007.gsb", "bessel"), ("carthage", "towgs84=-263.0,6.0,431.0", "clrk80ign"),
    ("hermannskogel", "towgs84=577.326,90.129,463.919,5.137,1.474,5.297,2.4232", "bessel"), ("ire65", "towgs84=482.530,-130.596,564.557,-1.042,-0.214,-0.631,8.15", "mod_airy"), ("nzgd49", "towgs84=59.47,-5.04,187.44,0.47,-0.1,1.024,-4.5993", "intl"), ("OSGB36", "towgs84=446.448,-125.157,542.060,0.1502,0.2470,0.8421,-20.4894", "airy")]

@[nospecialize] def Gen.proj_info.lone_init {α : Type} [Num α] (text : String) : (Option String) := Id.run do
  let mut spec : (Option String) := none
  for token in Rs.words text do
    let bare := (Rs.stripPrefix token (Rs.pChar '+')).getD token
    match Rs.stripPrefix bare (Rs.pStr "init=") with
    | some rest =>
      if spec.isSome = true then
        return none
      spec := some rest
    | _ =>
      if bare ≠ "no_defs" then
        return none
  return spec

@[nospecialize] def Gen.proj_info.keeps_pipeline {α : Type} [Num α] (step : (Array String)) : Bool :=
  step.any (fun (item : String) => (let key := (Rs.getO (Rs.split item (Rs.pChar '=')) 0).getD item; match key with | "inv" | "omit_inv" | "omit_fwd" => true | _ => false))

@[nospecialize] def Gen.proj_info.has_no_defs {α : Type} [Num α] (items : (Array String)) : Bool :=
  items.any (fun (item : String) => decide (item = "no_defs"))

@[nospecialize] def Gen.proj_info.has_shape {α : Type} [Num α] (items : (Array String)) : Bool :=
  items.any (fun (item : String) => (let key := (Rs.getO (Rs.split item (Rs.pChar '=')) 0).getD item; match key with | "ellps" | "datum" | "a" | "b" | "R" | "rf" => true | _ => false))

@[nospecialize] def Gen.proj_info.split_steps {α : Type} [Num α] (tokens : (Array String)) : (Array (Array String)) := Id.run do
  let mut steps : (Array (Array String)) := #[]
  let mut current : (Array String) := #[]
  let mut seen_step := false
  for token in Rs.slice tokens (1 : Int) (Int.ofNat tokens.size) do
    if token = "step" then
      if (seen_step = true) ∧ (¬ (current.isEmpty = true)) then
        let t'1 := current
        current := default
        steps := steps.push t'1
      seen_step := true
      continue
    if seen_step = true then
      current := current.push token
  if ¬ (current.isEmpty = true) then
    steps := steps.push current
  return steps

@[nospecialize] def Gen.proj_info.proj_kind {α : Type} [Num α] (text : String) : (Option String) :=
  (Rs.words text).findSome? (fun (token : String) => (let bare := (Rs.stripPrefix token (Rs.pChar '+')).getD token; Option.map (fun (x__ : String) => x__) (Rs.stripPrefix bare (Rs.pStr "proj="))))

@[nospecialize] def Gen.proj_info.bare_tokens {α : Type} [Num α] (text : String) : (Array String) :=
  ((Rs.words text).map (fun (token : String) => (Rs.stripPrefix token (Rs.pChar '+')).getD token)).filter (fun (item : String) => decide (item ≠ "type=crs"))

@[nospecialize] def Gen.proj_info.proj_name {α : Type} [Num α] (definition : String) : (Option String) :=
  Option.map (fun (x__ : String) => x__) ((Rs.words definition).findSome? (fun (token : String) => Rs.stripPrefix token (Rs.pStr "proj=")))

@[nospecialize] def Gen.proj_info.OPERATION_DESCRIPTION {α : Type} [Num α] : String :=
  "PROJ-based coordinate operation"

end ProjModel
