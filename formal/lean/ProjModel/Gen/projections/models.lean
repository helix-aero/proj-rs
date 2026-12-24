-- Written by formal/extract from src/projections/models/mod.rs. Do not edit.
import ProjModel.Text
import ProjModel.Gen.projections.models.defmodel
import ProjModel.Gen.projections.models.deformation
import ProjModel.Gen.projections.models.horner
import ProjModel.Gen.projections.models.tinshift

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

def Gen.projections.models.extra_keys {α : Type} [Num α] (name : String) : (Option (Array String)) :=
  match name with | "deformation" => some (Gen.projections.models.deformation.keys (α := α)) | "defmodel" => some (Gen.projections.models.defmodel.keys (α := α)) | "tinshift" => some (Gen.projections.models.tinshift.keys (α := α)) | "horner" => some (Gen.projections.models.horner.keys (α := α)) | _ => none

def Gen.projections.models.GLOBAL_KEYS {α : Type} [Num α] : (Array String) :=
  #["proj", "ellps", "datum", "a", "b", "rf",
    "f", "es", "e", "R", "R_A", "R_V",
    "R_a", "R_g", "R_h", "R_lat_a", "R_lat_g", "R_C",
    "lon_0", "lat_0", "x_0", "y_0", "z_0", "t_0",
    "k", "k_0", "units", "to_meter", "vunits", "vto_meter",
    "no_defs", "wktext", "type", "pm", "axis", "over",
    "geoc", "lon_wrap", "inv", "omit_fwd", "omit_inv"]

def Gen.projections.models.cdn_name {α : Type} [Num α] (name : String) : (Option String) := do
  let t'1 ← Rs.stripPrefix name (Rs.pStr "https://cdn.proj.org/")
  let rest := t'1
  if (((rest.isEmpty = true) ∨ ((Rs.contains rest (Rs.pChar '/')) = true)) ∨ ((Rs.contains rest (Rs.pChar '\\')) = true)) ∨ ((Rs.contains rest (Rs.pChar '?')) = true) then
    return (← none)
  some rest

end ProjModel
