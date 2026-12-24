-- Written by formal/extract from src/errno.rs. Do not edit.
import ProjModel.Text

set_option linter.unusedVariables false
set_option maxRecDepth 100000

namespace ProjModel

namespace Gen.errno

def PROJ_ERR_COORD_TRANSFM {α : Type} [Num α] : Int :=
  (2048 : Int)

def PROJ_ERR_COORD_TRANSFM_INVALID_COORD {α : Type} [Num α] : Int :=
  (Gen.errno.PROJ_ERR_COORD_TRANSFM (α := α) : Int) + (1 : Int)

def PROJ_ERR_COORD_TRANSFM_MISSING_TIME {α : Type} [Num α] : Int :=
  (Gen.errno.PROJ_ERR_COORD_TRANSFM (α := α) : Int) + (7 : Int)

def PROJ_ERR_COORD_TRANSFM_NO_OPERATION {α : Type} [Num α] : Int :=
  (Gen.errno.PROJ_ERR_COORD_TRANSFM (α := α) : Int) + (3 : Int)

def PROJ_ERR_COORD_TRANSFM_OUTSIDE_GRID {α : Type} [Num α] : Int :=
  (Gen.errno.PROJ_ERR_COORD_TRANSFM (α := α) : Int) + (4 : Int)

def PROJ_ERR_COORD_TRANSFM_OUTSIDE_PROJECTION_DOMAIN {α : Type} [Num α] : Int :=
  (Gen.errno.PROJ_ERR_COORD_TRANSFM (α := α) : Int) + (2 : Int)

def PROJ_ERR_INVALID_OP {α : Type} [Num α] : Int :=
  (1024 : Int)

def PROJ_ERR_INVALID_OP_FILE_NOT_FOUND_OR_INVALID {α : Type} [Num α] : Int :=
  (Gen.errno.PROJ_ERR_INVALID_OP (α := α) : Int) + (5 : Int)

def PROJ_ERR_INVALID_OP_WRONG_SYNTAX {α : Type} [Num α] : Int :=
  (Gen.errno.PROJ_ERR_INVALID_OP (α := α) : Int) + (1 : Int)

def PROJ_ERR_OTHER {α : Type} [Num α] : Int :=
  (4096 : Int)

def PROJ_ERR_OTHER_NETWORK_ERROR {α : Type} [Num α] : Int :=
  (Gen.errno.PROJ_ERR_OTHER (α := α) : Int) + (3 : Int)

def PROJ_ERR_OTHER_NO_INVERSE_OP {α : Type} [Num α] : Int :=
  (Gen.errno.PROJ_ERR_OTHER (α := α) : Int) + (2 : Int)

def PROJ_ERR_INVALID_OP_ILLEGAL_ARG_VALUE {α : Type} [Num α] : Int :=
  (Gen.errno.PROJ_ERR_INVALID_OP (α := α) : Int) + (3 : Int)

def PROJ_ERR_INVALID_OP_MISSING_ARG {α : Type} [Num α] : Int :=
  (Gen.errno.PROJ_ERR_INVALID_OP (α := α) : Int) + (2 : Int)

def PROJ_ERR_COORD_TRANSFM_GRID_AT_NODATA {α : Type} [Num α] : Int :=
  (Gen.errno.PROJ_ERR_COORD_TRANSFM (α := α) : Int) + (5 : Int)

def PROJ_ERR_COORD_TRANSFM_NO_CONVERGENCE {α : Type} [Num α] : Int :=
  (Gen.errno.PROJ_ERR_COORD_TRANSFM (α := α) : Int) + (6 : Int)

def PROJ_ERR_INVALID_OP_MUTUALLY_EXCLUSIVE_ARGS {α : Type} [Num α] : Int :=
  (Gen.errno.PROJ_ERR_INVALID_OP (α := α) : Int) + (4 : Int)

def PROJ_ERR_OTHER_API_MISUSE {α : Type} [Num α] : Int :=
  (Gen.errno.PROJ_ERR_OTHER (α := α) : Int) + (1 : Int)

def error_string {α : Type} [Num α] (code : Int) : (Option String) := Id.run do
  if code = (0 : Int) then
    return none
  let listed := if code = (Gen.errno.PROJ_ERR_INVALID_OP_WRONG_SYNTAX (α := α) : Int) then (some "Invalid PROJ string syntax") else if code = (Gen.errno.PROJ_ERR_INVALID_OP_MISSING_ARG (α := α) : Int) then (some "Missing argument") else if code = (Gen.errno.PROJ_ERR_INVALID_OP_ILLEGAL_ARG_VALUE (α := α) : Int) then (some "Invalid value for an argument") else if code = (Gen.errno.PROJ_ERR_INVALID_OP_MUTUALLY_EXCLUSIVE_ARGS (α := α) : Int) then (some "Mutually exclusive arguments") else if code = (Gen.errno.PROJ_ERR_INVALID_OP_FILE_NOT_FOUND_OR_INVALID (α := α) : Int) then (some "File not found or invalid") else if code = (Gen.errno.PROJ_ERR_COORD_TRANSFM_INVALID_COORD (α := α) : Int) then (some "Invalid coordinate") else if code = (Gen.errno.PROJ_ERR_COORD_TRANSFM_OUTSIDE_PROJECTION_DOMAIN (α := α) : Int) then (some "Point outside of projection domain") else if code = (Gen.errno.PROJ_ERR_COORD_TRANSFM_NO_OPERATION (α := α) : Int) then (some "No operation matching criteria found for coordinate") else if code = (Gen.errno.PROJ_ERR_COORD_TRANSFM_OUTSIDE_GRID (α := α) : Int) then (some "Coordinate to transform falls outside grid") else if code = (Gen.errno.PROJ_ERR_COORD_TRANSFM_GRID_AT_NODATA (α := α) : Int) then (some "Coordinate to transform falls into a grid cell that evaluates to nodata") else if code = (Gen.errno.PROJ_ERR_COORD_TRANSFM_NO_CONVERGENCE (α := α) : Int) then (some "Iterative method fails to converge on coordinate to transform") else if code = (Gen.errno.PROJ_ERR_COORD_TRANSFM_MISSING_TIME (α := α) : Int) then (some "Coordinate to transform lacks time") else if code = (Gen.errno.PROJ_ERR_OTHER_API_MISUSE (α := α) : Int) then (some "API misuse") else if code = (Gen.errno.PROJ_ERR_OTHER_NO_INVERSE_OP (α := α) : Int) then (some "No inverse operation") else if code = (Gen.errno.PROJ_ERR_OTHER_NETWORK_ERROR (α := α) : Int) then (some "Network error when accessing a remote resource") else none
  match listed with
  | .some text =>
    return some text
  | _ =>
    pure ()
  if (code > (0 : Int)) ∧ ((Rs.bitAnd code (Gen.errno.PROJ_ERR_INVALID_OP (α := α) : Int)) ≠ (0 : Int)) then
    return some "Unspecified error related to coordinate operation initialization"
  if (code > (0 : Int)) ∧ ((Rs.bitAnd code (Gen.errno.PROJ_ERR_COORD_TRANSFM (α := α) : Int)) ≠ (0 : Int)) then
    return some "Unspecified error related to coordinate transformation"
  return some ("Unknown error (code " ++ (toString code) ++ ")")

end Gen.errno

end ProjModel
