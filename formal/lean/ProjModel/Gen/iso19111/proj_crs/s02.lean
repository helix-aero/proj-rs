-- Written by formal/extract from src/iso19111/proj_crs.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.iso19111.model.s01
import ProjModel.Gen.iso19111.proj_crs.s01
import ProjModel.Gen.iso19111.projstring.s00

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.iso19111.proj_crs.named_datum {α : Type} [Num α] (frame : (Gen.iso19111.model.GeodeticReferenceFrame α)) (tokens : (Array (String × String))) (title : (Option String)) : (Gen.iso19111.model.GeodeticReferenceFrame α) := Id.run do
  let from_ellipsoid := #["R", "ellps", "a", "b", "rf", "f", "e", "es"].any (fun (key : String) => !((Gen.iso19111.projstring.token (α := α)) tokens key).isEmpty)
  if (¬ (from_ellipsoid = true)) ∨ (¬ (((Gen.iso19111.projstring.token (α := α)) tokens "datum").isEmpty = true)) then
    return frame
  let grids := (Gen.iso19111.projstring.token (α := α)) tokens "nadgrids"
  let towgs84 := (Gen.iso19111.projstring.token (α := α)) tokens "towgs84"
  let mut t'1 : String := default
  let t'2 := title
  match t'2 with
  | some title'3 =>
    t'1 := title'3
  | none =>
    if (¬ (grids.isEmpty = true)) then
      t'1 := (Gen.iso19111.model.GeodeticReferenceFrame.name (α := α) frame) ++ " using nadgrids=" ++ grids
    else
      match t'2 with
      | none =>
        if (¬ (towgs84.isEmpty = true)) then
          t'1 := (Gen.iso19111.model.GeodeticReferenceFrame.name (α := α) frame) ++ " using towgs84=" ++ towgs84
        else
          match t'2 with
          | none =>
            return frame
          | _ =>
            return default
      | _ =>
        match t'2 with
        | none =>
          return frame
        | _ =>
          return default
  | _ =>
    match t'2 with
    | none =>
      if (¬ (towgs84.isEmpty = true)) then
        t'1 := (Gen.iso19111.model.GeodeticReferenceFrame.name (α := α) frame) ++ " using towgs84=" ++ towgs84
      else
        match t'2 with
        | none =>
          return frame
        | _ =>
          return default
    | _ =>
      match t'2 with
      | none =>
        return frame
      | _ =>
        return default
  let name := t'1
  let mut frame'12 := frame
  frame'12 := ({ frame'12 with identified := (Gen.iso19111.model.Identified.named (α := α)) name } : (Gen.iso19111.model.GeodeticReferenceFrame α))
  return frame'12

@[nospecialize] def Gen.iso19111.proj_crs.titled_datum {α : Type} [Num α] (frame : (Gen.iso19111.model.GeodeticReferenceFrame α)) (tokens : (Array (String × String))) : (Gen.iso19111.model.GeodeticReferenceFrame α) :=
  (Gen.iso19111.proj_crs.named_datum (α := α)) frame tokens ((Gen.iso19111.proj_crs.title (α := α)) tokens)

@[nospecialize] def Gen.iso19111.proj_crs.grid_datum {α : Type} [Num α] (frame : (Gen.iso19111.model.GeodeticReferenceFrame α)) (tokens : (Array (String × String))) : (Gen.iso19111.model.GeodeticReferenceFrame α) :=
  (Gen.iso19111.proj_crs.named_datum (α := α)) frame tokens none

end ProjModel
