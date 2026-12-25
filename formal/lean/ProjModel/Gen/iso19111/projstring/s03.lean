-- Written by formal/extract from src/iso19111/projstring.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.iso19111.esri_parammap.s02
import ProjModel.Gen.iso19111.model.s00
import ProjModel.Gen.iso19111.model.s01
import ProjModel.Gen.iso19111.parammap.s01
import ProjModel.Gen.iso19111.projfam.s02
import ProjModel.Gen.iso19111.projstring.s00

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.iso19111.projstring.standard_parallel_of_scale {α : Type} [Num α] (k_text : String) (ellipsoid : (Gen.iso19111.model.Ellipsoid α)) : (Except Gen.iso19111.model.FactoryError α) := do
  let t'1 ← Except.mapError (fun (_ : Unit) => Gen.iso19111.model.FactoryError.Invalid "invalid value for k/k_0") (Rs.parseF k_text : Except Unit α)
  let k := t'1
  if ¬ ((decide ((0.0 : α) ≤ k) && decide (k ≤ (1.0 : α))) = true) then
    throw (Gen.iso19111.model.FactoryError.Invalid "k/k_0 should be in [0,1]")
  let es := (Gen.iso19111.esri_parammap.squared_eccentricity (α := α)) ellipsoid
  if (es < (0.0 : α)) ∨ (Num.eq es (1.0 : α)) then
    throw (Gen.iso19111.model.FactoryError.Invalid "Invalid flattening")
  return Rs.toDegrees (Num.acos (k * (Num.sqrt (((1.0 : α) - es) / ((1.0 : α) - ((k * k) * es))))))

@[nospecialize] def Gen.iso19111.projstring.method_spelling {α : Type} [Num α] (proj : String) (tokens : (Array (String × String))) (ellipsoid : (Gen.iso19111.model.Ellipsoid α)) : (Except Gen.iso19111.model.FactoryError (String × (Array (String × String)))) := do
  let mut tokens'1 := tokens
  let mut proj'2 := proj
  if proj'2 = "etmerc" then
    proj'2 := "tmerc"
  if proj'2 = "somerc" then
    proj'2 := "omerc"
    let oblique := #["alpha", "gamma", "lonc"].any (fun (key : String) => ((Gen.iso19111.projstring.param_token (α := α)) tokens'1 key).isSome)
    if ¬ (oblique = true) then
      tokens'1 := tokens'1.push ("alpha", "90")
      tokens'1 := tokens'1.push ("gamma", "90")
      match Option.map (fun (x__ : String) => x__) ((Gen.iso19111.projstring.param_token (α := α)) tokens'1 "lon_0") with
      | some lon_0 =>
        tokens'1 := tokens'1.push ("lonc", lon_0)
      | _ =>
        pure ()
  if (proj'2 = "cea") ∧ (((Gen.iso19111.projstring.param_token (α := α)) tokens'1 "lat_ts").isNone = true) then
    match (Gen.iso19111.projstring.param_token (α := α)) tokens'1 "k" with
    | some k_text =>
      let t'3 ← (Gen.iso19111.projstring.standard_parallel_of_scale (α := α)) k_text ellipsoid
      let lat_ts := t'3
      tokens'1 := tokens'1.filter (fun ((key, _) : (String × String)) => !((Gen.iso19111.projstring.is_scale_key (α := α)) key))
      tokens'1 := tokens'1.push ("lat_ts", Num.disp lat_ts)
    | _ =>
      pure ()
  return (proj'2, tokens'1)

@[nospecialize] def Gen.iso19111.projstring.parameter_default {α : Type} [Num α] (proj : String) (param : Gen.iso19111.parammap.ParamMap) (tokens : (Array (String × String))) : α := Id.run do
  match (Gen.iso19111.projfam.default_value (α := α)) proj param with
  | some value =>
    return value
  | _ =>
    pure ()
  if (proj = "omerc") ∧ (param.proj_name = (some "gamma")) then
    return (((Gen.iso19111.projstring.param_token (α := α)) tokens "alpha").bind (fun (text : String) => (Rs.parseF text : Except Unit α).toOption)).getD (0.0 : α)
  if (match proj with | "krovak" | "mod_krovak" => true | _ => false) = true then
    match param.epsg_code with
    | 8811 =>
      return (49.5 : α)
    | 8833 =>
      return (24.833333333333333 : α)
    | 1036 =>
      return (30.28813975277777776 : α)
    | 8818 =>
      return (78.5 : α)
    | 8819 =>
      return (0.9999 : α)
    | _ =>
      pure ()
  if param.unit = Gen.iso19111.model.UnitKind.Scale then
    return (1.0 : α)
  else
    return (0.0 : α)

end ProjModel
