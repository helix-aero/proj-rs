-- Written by formal/extract from src/iso19111/proj_crs.rs. Do not edit.
import ProjModel.Text
import ProjModel.Gen.iso19111.projstring

set_option linter.unusedVariables false
set_option maxRecDepth 100000

namespace ProjModel

namespace Gen.iso19111.proj_crs

inductive PseudoMercator where
  | Web
  | Other
deriving Inhabited, Repr, DecidableEq
def PseudoMercator.toIdx : PseudoMercator → Int
  | .Web => 0
  | .Other => 1

def pseudo_mercator {α : Type} [Num α] (tokens : (Array (String × String))) : (Option Gen.iso19111.proj_crs.PseudoMercator) := Id.run do
  let number := fun (key : String) => (Rs.parseF ((Gen.iso19111.projstring.token (α := α)) tokens key) : Except Unit α).toOption
  let a := (Gen.iso19111.projstring.token (α := α)) tokens "a"
  let same_axes := (!a.isEmpty) && (decide (a = ((Gen.iso19111.projstring.token (α := α)) tokens "b")))
  let unit_scale := decide ((match ((number "k").or (number "k_0")), (some (1.0 : α)) with | some x, some y => (decide (Num.eq x y)) | none, none => true | _, _ => false) = true)
  let zero_lat_ts := (Option.map (fun (lat_ts : α) => decide (Num.eq lat_ts (0.0 : α))) (number "lat_ts")).getD true
  let grids_null := decide (((Gen.iso19111.projstring.token (α := α)) tokens "nadgrids") = "@null")
  if ((((((Gen.iso19111.projstring.token (α := α)) tokens "proj") ≠ "merc") ∨ (¬ (same_axes = true))) ∨ (¬ (unit_scale = true))) ∨ (¬ (zero_lat_ts = true))) ∨ (¬ (grids_null = true)) then
    return none
  let zero := fun (key : String) => (Option.map (fun (value : α) => decide (Num.eq value (0.0 : α))) (number key)).getD true
  let web := ((((decide ((match (number "a"), (some (6378137.0 : α)) with | some x, some y => (decide (Num.eq x y)) | none, none => true | _, _ => false) = true)) && (zero "lon_0")) && (zero "lat_0")) && (zero "x_0")) && (zero "y_0")
  return some (if web = true then Gen.iso19111.proj_crs.PseudoMercator.Web else Gen.iso19111.proj_crs.PseudoMercator.Other)

def title {α : Type} [Num α] (tokens : (Array (String × String))) : (Option String) :=
  (let text := (Gen.iso19111.projstring.token (α := α)) tokens "title"; if (!text.isEmpty) then some text else none)

def title_or_unknown {α : Type} [Num α] (tokens : (Array (String × String))) : String :=
  ((Gen.iso19111.proj_crs.title (α := α)) tokens).getD "unknown"

end Gen.iso19111.proj_crs

end ProjModel
