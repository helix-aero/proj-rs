-- Written by formal/extract from src/api/error.rs. Do not edit.
import ProjModel.Text
import ProjModel.Gen.context
import ProjModel.Gen.errno

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

inductive Gen.api.error.Error where
  | InvalidInput (f0 : String)
  | Crs (f0 : String)
  | NoOperation (f0 : String)
  | MissingGrid (f0 : String)
  | Export (f0 : String)
  | OutsideDomain
  | OutsideGrid
  | MissingTime
  | NoInverse
  | InvalidCoordinate
  | Network
  | NoOperationForPoint
  | Database (f0 : String)
deriving Inhabited, Repr, DecidableEq

def Gen.api.error.Error.code {α : Type} [Num α] (self : Gen.api.error.Error) : Int :=
  match self with | Gen.api.error.Error.InvalidInput _ | Gen.api.error.Error.Crs _ => (Gen.errno.PROJ_ERR_INVALID_OP_WRONG_SYNTAX (α := α) : Int) | Gen.api.error.Error.NoOperation _ | Gen.api.error.Error.NoOperationForPoint => (Gen.errno.PROJ_ERR_COORD_TRANSFM_NO_OPERATION (α := α) : Int) | Gen.api.error.Error.MissingGrid _ => (Gen.errno.PROJ_ERR_INVALID_OP_FILE_NOT_FOUND_OR_INVALID (α := α) : Int) | Gen.api.error.Error.Export _ | Gen.api.error.Error.Database _ => (Gen.errno.PROJ_ERR_OTHER (α := α) : Int) | Gen.api.error.Error.OutsideDomain => (Gen.errno.PROJ_ERR_COORD_TRANSFM_OUTSIDE_PROJECTION_DOMAIN (α := α) : Int) | Gen.api.error.Error.OutsideGrid => (Gen.errno.PROJ_ERR_COORD_TRANSFM_OUTSIDE_GRID (α := α) : Int) | Gen.api.error.Error.MissingTime => (Gen.errno.PROJ_ERR_COORD_TRANSFM_MISSING_TIME (α := α) : Int) | Gen.api.error.Error.NoInverse => (Gen.errno.PROJ_ERR_OTHER_NO_INVERSE_OP (α := α) : Int) | Gen.api.error.Error.InvalidCoordinate => (Gen.errno.PROJ_ERR_COORD_TRANSFM_INVALID_COORD (α := α) : Int) | Gen.api.error.Error.Network => (Gen.errno.PROJ_ERR_OTHER_NETWORK_ERROR (α := α) : Int)

def Gen.api.error.Error.from_TransformError {α : Type} [Num α] (error : Gen.engine.TransformError) : Gen.api.error.Error :=
  match error with | Gen.engine.TransformError.OutsideDomain => Gen.api.error.Error.OutsideDomain | Gen.engine.TransformError.OutsideGrid => Gen.api.error.Error.OutsideGrid | Gen.engine.TransformError.MissingTime => Gen.api.error.Error.MissingTime | Gen.engine.TransformError.NoInverse => Gen.api.error.Error.NoInverse | Gen.engine.TransformError.InvalidCoord | Gen.engine.TransformError.NonFinite => Gen.api.error.Error.InvalidCoordinate | Gen.engine.TransformError.NetworkUnavailable => Gen.api.error.Error.Network

def Gen.api.error.Error.from_AlternativeError {α : Type} [Num α] (error : Gen.iso19111.alternatives.AlternativeError) : Gen.api.error.Error :=
  match error with | Gen.iso19111.alternatives.AlternativeError.MissingGrid text => Gen.api.error.Error.MissingGrid text | Gen.iso19111.alternatives.AlternativeError.NoOperation => Gen.api.error.Error.NoOperationForPoint | Gen.iso19111.alternatives.AlternativeError.Network => Gen.api.error.Error.Network | Gen.iso19111.alternatives.AlternativeError.Fallback error'1 => Gen.api.error.Error.from_TransformError (α := α) error'1

end ProjModel
