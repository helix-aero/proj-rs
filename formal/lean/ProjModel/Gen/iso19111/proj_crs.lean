-- Written by formal/extract from src/iso19111/proj_crs.rs. Do not edit.
import ProjModel.Text
import ProjModel.Gen.context

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

inductive Gen.iso19111.proj_crs.PseudoMercator where
  | Web
  | Other
deriving Inhabited, Repr, DecidableEq
def Gen.iso19111.proj_crs.PseudoMercator.toIdx : Gen.iso19111.proj_crs.PseudoMercator → Int
  | .Web => 0
  | .Other => 1

def Gen.iso19111.proj_crs.named_datum {α : Type} [Num α] (frame : (Gen.iso19111.model.GeodeticReferenceFrame α)) (tokens : (Array (String × String))) (title : (Option String)) : (Gen.iso19111.model.GeodeticReferenceFrame α) := Id.run do
  let from_ellipsoid := #["R", "ellps", "a", "b", "rf", "f", "e", "es"].any (fun (key : String) => !((Gen.iso19111.projstring.token (α := α)) tokens key).isEmpty)
  if (¬ (from_ellipsoid = true)) ∨ (¬ (((Gen.iso19111.projstring.token (α := α)) tokens "datum").isEmpty = true)) then
    return frame
  let grids := (Gen.iso19111.projstring.token (α := α)) tokens "nadgrids"
  let towgs84 := (Gen.iso19111.projstring.token (α := α)) tokens "towgs84"
  let mut t'1 : String := default
  let t'2 := title
  match t'2 with
  | .some title'3 =>
    t'1 := title'3
  | .none =>
    if (¬ (grids.isEmpty = true)) then
      t'1 := (Gen.iso19111.model.GeodeticReferenceFrame.name (α := α) frame) ++ " using nadgrids=" ++ grids
    else
      match t'2 with
      | .none =>
        if (¬ (towgs84.isEmpty = true)) then
          t'1 := (Gen.iso19111.model.GeodeticReferenceFrame.name (α := α) frame) ++ " using towgs84=" ++ towgs84
        else
          match t'2 with
          | .none =>
            return frame
          | _ =>
            return default
      | _ =>
        match t'2 with
        | .none =>
          return frame
        | _ =>
          return default
  | _ =>
    match t'2 with
    | .none =>
      if (¬ (towgs84.isEmpty = true)) then
        t'1 := (Gen.iso19111.model.GeodeticReferenceFrame.name (α := α) frame) ++ " using towgs84=" ++ towgs84
      else
        match t'2 with
        | .none =>
          return frame
        | _ =>
          return default
    | _ =>
      match t'2 with
      | .none =>
        return frame
      | _ =>
        return default
  let name := t'1
  let mut frame'12 := frame
  frame'12 := ({ frame'12 with identified := (Gen.iso19111.model.Identified.named (α := α)) name } : (Gen.iso19111.model.GeodeticReferenceFrame α))
  return frame'12

def Gen.iso19111.proj_crs.grid_datum {α : Type} [Num α] (frame : (Gen.iso19111.model.GeodeticReferenceFrame α)) (tokens : (Array (String × String))) : (Gen.iso19111.model.GeodeticReferenceFrame α) :=
  (Gen.iso19111.proj_crs.named_datum (α := α)) frame tokens none

def Gen.iso19111.proj_crs.pseudo_mercator {α : Type} [Num α] (tokens : (Array (String × String))) : (Option Gen.iso19111.proj_crs.PseudoMercator) := Id.run do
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

def Gen.iso19111.proj_crs.title {α : Type} [Num α] (tokens : (Array (String × String))) : (Option String) :=
  (let text := (Gen.iso19111.projstring.token (α := α)) tokens "title"; if (!text.isEmpty) then some text else none)

def Gen.iso19111.proj_crs.title_or_unknown {α : Type} [Num α] (tokens : (Array (String × String))) : String :=
  ((Gen.iso19111.proj_crs.title (α := α)) tokens).getD "unknown"

def Gen.iso19111.proj_crs.titled_datum {α : Type} [Num α] (frame : (Gen.iso19111.model.GeodeticReferenceFrame α)) (tokens : (Array (String × String))) : (Gen.iso19111.model.GeodeticReferenceFrame α) :=
  (Gen.iso19111.proj_crs.named_datum (α := α)) frame tokens ((Gen.iso19111.proj_crs.title (α := α)) tokens)

end ProjModel
