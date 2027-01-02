-- Written by formal/extract from src/errno.rs. Do not edit.
import ProjModel.World

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.errno.PROJ_ERR_INVALID_OP {α : Type} [Num α] : Int :=
  (1024 : Int)

@[nospecialize] def Gen.errno.PROJ_ERR_INVALID_OP_ILLEGAL_ARG_VALUE {α : Type} [Num α] : Int :=
  (Gen.errno.PROJ_ERR_INVALID_OP (α := α) : Int) + (3 : Int)

@[nospecialize] def Gen.errno.PROJ_ERR_INVALID_OP_MISSING_ARG {α : Type} [Num α] : Int :=
  (Gen.errno.PROJ_ERR_INVALID_OP (α := α) : Int) + (2 : Int)

@[nospecialize] def Gen.errno.PROJ_ERR_INVALID_OP_MUTUALLY_EXCLUSIVE_ARGS {α : Type} [Num α] : Int :=
  (Gen.errno.PROJ_ERR_INVALID_OP (α := α) : Int) + (4 : Int)

@[nospecialize] def Gen.errno.PROJ_ERR_INVALID_OP_FILE_NOT_FOUND_OR_INVALID {α : Type} [Num α] : Int :=
  (Gen.errno.PROJ_ERR_INVALID_OP (α := α) : Int) + (5 : Int)

@[nospecialize] def Gen.errno.PROJ_ERR_OTHER {α : Type} [Num α] : Int :=
  (4096 : Int)

@[nospecialize] def Gen.errno.PROJ_ERR_INVALID_OP_WRONG_SYNTAX {α : Type} [Num α] : Int :=
  (Gen.errno.PROJ_ERR_INVALID_OP (α := α) : Int) + (1 : Int)

@[nospecialize] def Gen.errno.PROJ_ERR_OTHER_NO_INVERSE_OP {α : Type} [Num α] : Int :=
  (Gen.errno.PROJ_ERR_OTHER (α := α) : Int) + (2 : Int)

@[nospecialize] def Gen.errno.PROJ_ERR_COORD_TRANSFM {α : Type} [Num α] : Int :=
  (2048 : Int)

@[nospecialize] def Gen.errno.PROJ_ERR_COORD_TRANSFM_GRID_AT_NODATA {α : Type} [Num α] : Int :=
  (Gen.errno.PROJ_ERR_COORD_TRANSFM (α := α) : Int) + (5 : Int)

@[nospecialize] def Gen.errno.PROJ_ERR_COORD_TRANSFM_INVALID_COORD {α : Type} [Num α] : Int :=
  (Gen.errno.PROJ_ERR_COORD_TRANSFM (α := α) : Int) + (1 : Int)

@[nospecialize] def Gen.errno.PROJ_ERR_COORD_TRANSFM_MISSING_TIME {α : Type} [Num α] : Int :=
  (Gen.errno.PROJ_ERR_COORD_TRANSFM (α := α) : Int) + (7 : Int)

@[nospecialize] def Gen.errno.PROJ_ERR_COORD_TRANSFM_NO_CONVERGENCE {α : Type} [Num α] : Int :=
  (Gen.errno.PROJ_ERR_COORD_TRANSFM (α := α) : Int) + (6 : Int)

@[nospecialize] def Gen.errno.PROJ_ERR_COORD_TRANSFM_NO_OPERATION {α : Type} [Num α] : Int :=
  (Gen.errno.PROJ_ERR_COORD_TRANSFM (α := α) : Int) + (3 : Int)

@[nospecialize] def Gen.errno.PROJ_ERR_COORD_TRANSFM_OUTSIDE_GRID {α : Type} [Num α] : Int :=
  (Gen.errno.PROJ_ERR_COORD_TRANSFM (α := α) : Int) + (4 : Int)

@[nospecialize] def Gen.errno.PROJ_ERR_COORD_TRANSFM_OUTSIDE_PROJECTION_DOMAIN {α : Type} [Num α] : Int :=
  (Gen.errno.PROJ_ERR_COORD_TRANSFM (α := α) : Int) + (2 : Int)

@[nospecialize] def Gen.errno.PROJ_ERR_OTHER_API_MISUSE {α : Type} [Num α] : Int :=
  (Gen.errno.PROJ_ERR_OTHER (α := α) : Int) + (1 : Int)

@[nospecialize] def Gen.errno.PROJ_ERR_OTHER_NETWORK_ERROR {α : Type} [Num α] : Int :=
  (Gen.errno.PROJ_ERR_OTHER (α := α) : Int) + (3 : Int)

@[nospecialize] def Gen.errno.error_string {α : Type} [Num α] (code : Int) : (Option String) := Id.run do
  if code = (0 : Int) then
    return none
  let listed := (let t'1 := code; (let part__2 := t'1; if (part__2 = (Gen.errno.PROJ_ERR_INVALID_OP_WRONG_SYNTAX (α := α) : Int)) then (some "Invalid PROJ string syntax") else (let part__3 := t'1; if (part__3 = (Gen.errno.PROJ_ERR_INVALID_OP_MISSING_ARG (α := α) : Int)) then (some "Missing argument") else (let part__4 := t'1; if (part__4 = (Gen.errno.PROJ_ERR_INVALID_OP_ILLEGAL_ARG_VALUE (α := α) : Int)) then (some "Invalid value for an argument") else (let part__5 := t'1; if (part__5 = (Gen.errno.PROJ_ERR_INVALID_OP_MUTUALLY_EXCLUSIVE_ARGS (α := α) : Int)) then (some "Mutually exclusive arguments") else (let part__6 := t'1; if (part__6 = (Gen.errno.PROJ_ERR_INVALID_OP_FILE_NOT_FOUND_OR_INVALID (α := α) : Int)) then (some "File not found or invalid") else (let part__7 := t'1; if (part__7 = (Gen.errno.PROJ_ERR_COORD_TRANSFM_INVALID_COORD (α := α) : Int)) then (some "Invalid coordinate") else (let part__8 := t'1; if (part__8 = (Gen.errno.PROJ_ERR_COORD_TRANSFM_OUTSIDE_PROJECTION_DOMAIN (α := α) : Int)) then (some "Point outside of projection domain") else (let part__9 := t'1; if (part__9 = (Gen.errno.PROJ_ERR_COORD_TRANSFM_NO_OPERATION (α := α) : Int)) then (some "No operation matching criteria found for coordinate") else (let part__10 := t'1; if (part__10 = (Gen.errno.PROJ_ERR_COORD_TRANSFM_OUTSIDE_GRID (α := α) : Int)) then (some "Coordinate to transform falls outside grid") else (let part__11 := t'1; if (part__11 = (Gen.errno.PROJ_ERR_COORD_TRANSFM_GRID_AT_NODATA (α := α) : Int)) then (some "Coordinate to transform falls into a grid cell that evaluates to nodata") else (let part__12 := t'1; if (part__12 = (Gen.errno.PROJ_ERR_COORD_TRANSFM_NO_CONVERGENCE (α := α) : Int)) then (some "Iterative method fails to converge on coordinate to transform") else (let part__13 := t'1; if (part__13 = (Gen.errno.PROJ_ERR_COORD_TRANSFM_MISSING_TIME (α := α) : Int)) then (some "Coordinate to transform lacks time") else (let part__14 := t'1; if (part__14 = (Gen.errno.PROJ_ERR_OTHER_API_MISUSE (α := α) : Int)) then (some "API misuse") else (let part__15 := t'1; if (part__15 = (Gen.errno.PROJ_ERR_OTHER_NO_INVERSE_OP (α := α) : Int)) then (some "No inverse operation") else (let part__16 := t'1; if (part__16 = (Gen.errno.PROJ_ERR_OTHER_NETWORK_ERROR (α := α) : Int)) then (some "Network error when accessing a remote resource") else (match t'1 with | _ => none)))))))))))))))))
  match listed with
  | some text =>
    return some text
  | _ =>
    pure ()
  if (code > (0 : Int)) ∧ ((Rs.bitAnd code (Gen.errno.PROJ_ERR_INVALID_OP (α := α) : Int)) ≠ (0 : Int)) then
    return some "Unspecified error related to coordinate operation initialization"
  if (code > (0 : Int)) ∧ ((Rs.bitAnd code (Gen.errno.PROJ_ERR_COORD_TRANSFM (α := α) : Int)) ≠ (0 : Int)) then
    return some "Unspecified error related to coordinate transformation"
  return some ("Unknown error (code " ++ (toString code) ++ ")")

end ProjModel
