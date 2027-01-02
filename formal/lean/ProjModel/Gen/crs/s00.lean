-- Written by formal/extract from src/crs.rs. Do not edit.
import ProjModel.World

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.crs.bare {α : Type} [Num α] (word : String) : String :=
  (Rs.stripPrefix word (Rs.pChar '+')).getD word

@[nospecialize] def Gen.crs.chomp_init_line {α : Type} [Num α] (line : String) : String :=
  (let line'1 := (Rs.getO (Rs.split line (Rs.pChar '#')) 0).getD default; Rs.trimMatches line'1 (Rs.pFn (fun (ch : Char) => (Rs.isWs ch) || (decide (ch = ';')))))

@[nospecialize] def Gen.crs.is_dictionary_spec {α : Type} [Num α] (spec : String) : Bool :=
  (let lower := Rs.lower spec; (((Rs.contains spec (Rs.pChar ':')) && (!(Rs.startsWith lower (Rs.pStr "epsg:")))) && (!(Rs.startsWith lower (Rs.pStr "ignf:")))) && (!(Rs.startsWith lower (Rs.pStr "nad27:"))))

@[nospecialize] def Gen.crs.dictionary_spec {α : Type} [Num α] (word : String) : (Option String) :=
  (Rs.stripPrefix ((Gen.crs.bare (α := α)) word) (Rs.pStr "init=")).filter (fun (spec : String) => (Gen.crs.is_dictionary_spec (α := α)) spec)

@[nospecialize] def Gen.crs.is_inverted {α : Type} [Num α] (words : (Array String)) : Bool :=
  decide ((Int.tmod (Int.ofNat (words.filter (fun (word : String) => decide (((Gen.crs.bare (α := α)) word) = "inv"))).size) (2 : Int)) = (1 : Int))

@[nospecialize] def Gen.crs.split_steps {α : Type} [Num α] (words : (Array String)) : (Array (Array String)) := Id.run do
  let mut groups : (Array (Array String)) := #[]
  let mut group : (Array String) := #[]
  for word in words do
    if ((Gen.crs.bare (α := α)) word) = "step" then
      groups := groups.push group
      group := #[]
    else
      group := group.push word
  groups := groups.push group
  return groups

@[nospecialize] def Gen.crs.inlined_steps {α : Type} [Num α] (section' : (Array String)) (own : (Array String)) (header : (Array String)) : (Array String) := Id.run do
  let words := section'.map (fun (x__ : String) => x__)
  let groups := (Gen.crs.split_steps (α := α)) words
  let backwards := decide (((Gen.crs.is_inverted (α := α)) own) ≠ ((Gen.crs.is_inverted (α := α)) (Rs.idx groups (0 : Int))))
  let shared := ((own ++ (Rs.idx groups (0 : Int))) ++ header).filter (fun (word : String) => !(match (Gen.crs.bare (α := α)) word with | "inv" | "proj=pipeline" => true | _ => false))
  let mut steps := Rs.slice groups (1 : Int) (Int.ofNat groups.size)
  if backwards = true then
    steps := steps.reverse
  let mut out : (Array String) := #[]
  for words'1 in steps do
    out := out.push "+step"
    if ((Gen.crs.is_inverted (α := α)) words'1) ≠ backwards then
      out := out.push "+inv"
    for word in words'1.filter (fun (word : String) => decide (((Gen.crs.bare (α := α)) word) ≠ "inv")) do
      out := out.push word
    out := out ++ (shared.map (fun (word : String) => word))
  return out

inductive Gen.crs.LoadedKind where
  | Geographic
  | Geocentric
  | Projected
deriving Inhabited, Repr, DecidableEq
def Gen.crs.LoadedKind.toIdx : Gen.crs.LoadedKind → Int
  | .Geographic => 0
  | .Geocentric => 1
  | .Projected => 2

structure Gen.crs.Loaded where
  kind : Gen.crs.LoadedKind
  definition : String
deriving Inhabited, Repr, DecidableEq

@[nospecialize] def Gen.crs.format_f64 {α : Type} [Num α] (value : α) : String := Id.run do
  let mut text := Num.fixed 15 value
  match Rs.find text (Rs.pChar '.') with
  | some dot =>
    for _ in [0:Rs.loopFuel] do
      if ¬ (((Rs.endsWith text (Rs.pChar '0')) = true) ∧ ((Rs.slen text) > (dot + (2 : Int)))) then break
      let t'1 := (Rs.chars text).back?
      text := String.ofList text.toList.dropLast
  | _ =>
    pure ()
  return text

structure Gen.crs.Earth (α : Type) where
  a : α
  rf : (Option α)
  b : (Option α)
deriving Inhabited

@[nospecialize] def Gen.crs.i64_to_f64 {α : Type} [Num α] (value : Int) : α :=
  (Num.ofInt value : α)

@[nospecialize] def Gen.crs.ellipsoid_clause {α : Type} [Num α] (earth : (Gen.crs.Earth α)) : String :=
  match earth.rf.filter (fun (rf : α) => decide (rf > (0.0 : α))) with | some rf => "+a=" ++ ((Gen.crs.format_f64 (α := α)) earth.a) ++ " +rf=" ++ ((Gen.crs.format_f64 (α := α)) rf) | _ => (match earth.b with | some b => "+a=" ++ ((Gen.crs.format_f64 (α := α)) earth.a) ++ " +b=" ++ ((Gen.crs.format_f64 (α := α)) b) | _ => "+a=" ++ ((Gen.crs.format_f64 (α := α)) earth.a) ++ " +b=" ++ ((Gen.crs.format_f64 (α := α)) earth.a))

inductive Gen.crs.ParamUse where
  | Key (f0 : String)
  | Skip
  | Reject
deriving Inhabited, Repr, DecidableEq

structure Gen.crs.RawParam (α : Type) where
  code : Int
  value : α
  unit_type : String
  conv : (Option α)
  unit_name : String
deriving Inhabited

@[nospecialize] def Gen.crs.real_to_i64 {α : Type} [Num α] (value : α) : Int :=
  Rs.satInt (-(2 ^ 63)) (2 ^ 63 - 1) value

structure Gen.crs.MethodSpec where
  proj : String
  flags : (Array String)
  sphere_radius : Bool
deriving Inhabited, Repr, DecidableEq

@[nospecialize] def Gen.crs.method_spec {α : Type} [Num α] (method : Int) : (Option Gen.crs.MethodSpec) := Id.run do
  let spec := fun proj (flags : (Array String)) sphere_radius => ({ proj := proj, flags := flags, sphere_radius := sphere_radius } : Gen.crs.MethodSpec)
  let mut t'1 : Gen.crs.MethodSpec := default
  match method with
  | 9807 | 1111 =>
    t'1 := spec "tmerc" #[] false
  | 9824 =>
    t'1 := spec "tmerczoned" #[] false
  | 9822 =>
    t'1 := spec "aea" #[] false
  | 9801 | 1102 | 9802 | 9803 | 1051 =>
    t'1 := spec "lcc" #[] false
  | 1125 | 9832 =>
    t'1 := spec "aeqd" #[] false
  | 9831 =>
    t'1 := spec "aeqd" #["guam"] false
  | 9827 =>
    t'1 := spec "bonne" #[] false
  | 9835 =>
    t'1 := spec "cea" #[] false
  | 9834 =>
    t'1 := spec "cea" #["R_A"] false
  | 9806 =>
    t'1 := spec "cass" #[] false
  | 9833 =>
    t'1 := spec "cass" #["hyperbolic"] false
  | 1119 =>
    t'1 := spec "eqdc" #[] false
  | 1028 | 1029 =>
    t'1 := spec "eqc" #[] false
  | 9812 =>
    t'1 := spec "omerc" #["no_uoff"] false
  | 9815 =>
    t'1 := spec "omerc" #[] false
  | 1041 =>
    t'1 := spec "krovak" #[] false
  | 1043 =>
    t'1 := spec "mod_krovak" #[] false
  | 9820 =>
    t'1 := spec "laea" #[] false
  | 1027 =>
    t'1 := spec "laea" #["R_A"] false
  | 9804 | 9805 =>
    t'1 := spec "merc" #[] false
  | 1024 =>
    t'1 := spec "merc" #[] true
  | 1026 =>
    t'1 := spec "merc" #["R_C"] false
  | 9811 =>
    t'1 := spec "nzmg" #[] false
  | 9809 =>
    t'1 := spec "sterea" #[] false
  | 9840 | 1130 =>
    t'1 := spec "ortho" #[] false
  | 9818 =>
    t'1 := spec "poly" #[] false
  | 9810 | 9829 =>
    t'1 := spec "stere" #[] false
  | 9813 =>
    t'1 := spec "labrd" #[] false
  | 9838 =>
    t'1 := spec "nsper" #["ellipsoidal"] false
  | 1052 =>
    t'1 := spec "col_urban" #[] false
  | 9836 =>
    t'1 := spec "topocentric" #[] false
  | _ =>
    return none
  return some t'1

@[nospecialize] def Gen.crs.sexagesimal_to_degrees {α : Type} [Num α] (value : α) : (Except String α) := do
  let sign := if (Num.isSignNegative value) = true then (-1.0 : α) else (1.0 : α)
  let value'1 := Num.abs value
  let degrees := Num.floor value'1
  let minute_scaled := (value'1 - degrees) * (100.0 : α)
  let minutes := Num.floor (minute_scaled + (1.0e-8 : α))
  let mut seconds := (minute_scaled - minutes) * (100.0 : α)
  if seconds < (0.0 : α) then
    seconds := (0.0 : α)
  if (minutes ≥ (60.0 : α)) ∨ (seconds ≥ ((60.0 : α) + (1.0e-4 : α))) then
    throw ("sexagesimal value " ++ (Num.disp value'1) ++ " is not a DMS angle")
  return sign * ((degrees + (minutes / (60.0 : α))) + (seconds / (3600.0 : α)))

@[nospecialize] def Gen.crs.to_degrees {α : Type} [Num α] (value : α) (conv : (Option α)) (name : String) : (Except String α) := do
  if (conv.isNone = true) ∨ ((Rs.contains (Rs.lower name) (Rs.pStr "sexagesimal")) = true) then
    return (← (Gen.crs.sexagesimal_to_degrees (α := α)) value)
  let conv'1 := conv.getD (1.0 : α)
  if (Num.abs (conv'1 - ((Num.pi : α) / (180.0 : α)))) < (1.0e-12 : α) then
    return value
  return Rs.toDegrees (value * conv'1)

@[nospecialize] def Gen.crs.to_metres {α : Type} [Num α] (value : α) (conv : (Option α)) : (Except String α) := do
  let t'1 ← Rs.okOr conv "length unit has no conversion factor"
  let factor := t'1
  return value * factor

@[nospecialize] def Gen.crs.to_scale {α : Type} [Num α] (value : α) (conv : (Option α)) : (Except String α) :=
  (let factor := conv.getD (1.0 : α); if (Num.abs (factor - (1.0 : α))) < (1.0e-12 : α) then (.ok value) else (.ok (value * factor)))

@[nospecialize] def Gen.crs.param_number {α : Type} [Num α] (param : (Gen.crs.RawParam α)) (u_key : String) : (Except String α) :=
  match param.unit_type with | "angle" => (Gen.crs.to_degrees (α := α)) param.value param.conv param.unit_name | "length" => (Gen.crs.to_metres (α := α)) param.value param.conv | "scale" => (Gen.crs.to_scale (α := α)) param.value param.conv | "" => .ok param.value | other => .error ("parameter unit type `" ++ other ++ "` is not built")

@[nospecialize] def Gen.crs.param_use {α : Type} [Num α] (method : Int) (param : Int) : Gen.crs.ParamUse := Id.run do
  if ((decide ((method = (1041 : Int)) ∨ (method = (1043 : Int)))) = true) ∧ ((decide ((param = (1036 : Int)) ∨ (param = (8818 : Int)) ∨ (param = (8819 : Int)))) = true) then
    return Gen.crs.ParamUse.Skip
  if (method = (9838 : Int)) ∧ (param = (8836 : Int)) then
    return Gen.crs.ParamUse.Key "h_0"
  if (method = (9827 : Int)) ∧ (param = (8801 : Int)) then
    return Gen.crs.ParamUse.Key "lat_1"
  if ((decide ((method = (9834 : Int)) ∨ (method = (9835 : Int)) ∨ (method = (1028 : Int)) ∨ (method = (1029 : Int)) ∨ (method = (9805 : Int)))) = true) ∧ (param = (8823 : Int)) then
    return Gen.crs.ParamUse.Key "lat_ts"
  if ((decide ((method = (9812 : Int)) ∨ (method = (9815 : Int)))) = true) ∧ (param = (8812 : Int)) then
    return Gen.crs.ParamUse.Key "lonc"
  if (method = (9813 : Int)) ∧ (param = (8813 : Int)) then
    return Gen.crs.ParamUse.Key "azi"
  if (method = (1051 : Int)) ∧ (param = (1038 : Int)) then
    return Gen.crs.ParamUse.Key "k_0"
  if (method = (9824 : Int)) ∧ (param = (8830 : Int)) then
    return Gen.crs.ParamUse.Key "lon_0"
  if (method = (9824 : Int)) ∧ (param = (8831 : Int)) then
    return Gen.crs.ParamUse.Key "width"
  match param with
  | 8801 | 8821 | 8811 | 8834 =>
    return Gen.crs.ParamUse.Key "lat_0"
  | 8802 | 8822 | 8812 | 8833 | 8835 =>
    return Gen.crs.ParamUse.Key "lon_0"
  | 8805 | 8815 =>
    return Gen.crs.ParamUse.Key "k_0"
  | 8806 | 8826 | 8816 =>
    return Gen.crs.ParamUse.Key "x_0"
  | 8807 | 8827 | 8817 =>
    return Gen.crs.ParamUse.Key "y_0"
  | 8823 =>
    return Gen.crs.ParamUse.Key "lat_1"
  | 8824 =>
    return Gen.crs.ParamUse.Key "lat_2"
  | 8813 =>
    return Gen.crs.ParamUse.Key "alpha"
  | 8814 =>
    return Gen.crs.ParamUse.Key "gamma"
  | 8832 =>
    return Gen.crs.ParamUse.Key "lat_ts"
  | 8840 =>
    return Gen.crs.ParamUse.Key "h"
  | 1039 =>
    return Gen.crs.ParamUse.Key "h_0"
  | 8837 =>
    return Gen.crs.ParamUse.Key "X_0"
  | 8838 =>
    return Gen.crs.ParamUse.Key "Y_0"
  | 8839 =>
    return Gen.crs.ParamUse.Key "Z_0"
  | _ =>
    return Gen.crs.ParamUse.Reject

@[nospecialize] def Gen.crs.authority_code {α : Type} [Num α] (text : String) : (Option Int) := do
  let t'1 ← Rs.splitOnce text (Rs.pChar ':')
  let (authority, code) := t'1
  if ¬ ((Rs.eqIgnoreCase authority "EPSG") = true) then
    return (← none)
  (Rs.parseInt 0 (2 ^ 32 - 1) code).toOption

@[nospecialize] def Gen.crs.is_ellipsoid_key {α : Type} [Num α] (bare : String) : Bool :=
  (let key := (Rs.getO (Rs.split bare (Rs.pChar '=')) 0).getD default; match key with | "ellps" | "datum" | "a" | "b" | "rf" | "f" | "es" | "e" | "R" => true | _ => false)

@[nospecialize] def Gen.crs.is_topocentric_crs {α : Type} [Num α] (definition : String) : Bool :=
  (let tokens := (Rs.words definition).map (fun (token : String) => Rs.trimStartMatches token (Rs.pChar '+')); (tokens.contains "proj=topocentric") && (tokens.contains "type=crs"))

end ProjModel
