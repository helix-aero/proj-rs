-- Written by formal/extract from src/gie.rs. Do not edit.
import ProjModel.Base
import ProjModel.Gen.engine

set_option linter.unusedVariables false
set_option maxRecDepth 100000

namespace ProjModel

namespace Gen.gie

structure Counts where
  passed : Int
  failed : Int
  skipped : Int
deriving Inhabited, Repr, DecidableEq

inductive Readiness where
  | Ready
  | Unsupported
  | Rejected
  | RejectedNoInverse
deriving Inhabited, Repr, DecidableEq
def Readiness.toIdx : Readiness → Int
  | .Ready => 0
  | .Unsupported => 1
  | .Rejected => 2
  | .RejectedNoInverse => 3

structure Report where
  counts : Gen.gie.Counts
  notes : (Array String)
deriving Inhabited, Repr, DecidableEq

def deg_to_rad {α : Type} [Num α] (coord : (Gen.engine.Coord α)) : (Gen.engine.Coord α) :=
  ({ x := Rs.toRadians coord.x, y := Rs.toRadians coord.y, z := coord.z, t := coord.t } : (Gen.engine.Coord α))

def errno_name {α : Type} [Num α] (error : Gen.engine.TransformError) : String :=
  match error with | Gen.engine.TransformError.OutsideDomain => "coord_transfm_outside_projection_domain" | Gen.engine.TransformError.OutsideGrid => "coord_transfm_outside_grid" | Gen.engine.TransformError.MissingTime => "coord_transfm_missing_time" | Gen.engine.TransformError.InvalidCoord => "coord_transfm_invalid_coord" | Gen.engine.TransformError.NoInverse => "no_inverse_op" | Gen.engine.TransformError.NonFinite => "coord_transfm_invalid_coord" | Gen.engine.TransformError.NetworkUnavailable => "network_error"

end Gen.gie

end ProjModel
