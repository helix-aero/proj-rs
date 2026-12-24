-- Written by formal/extract from src/proj_iso.rs. Do not edit.
import ProjModel.Base
import ProjModel.Gen.engine
import ProjModel.Gen.proj.raw

set_option linter.unusedVariables false
set_option maxRecDepth 100000

namespace ProjModel

namespace Gen.proj_iso

inductive AxisOrder where
  | Normalized
  | Authority
deriving Inhabited, Repr, DecidableEq
def AxisOrder.toIdx : AxisOrder → Int
  | .Normalized => 0
  | .Authority => 1

def DEFERRED_TEXT {α : Type} [Num α] : String :=
  "unavailable until proj_trans is called"

inductive Lead where
  | LatOrNorthing
  | LonOrEasting
deriving Inhabited, Repr, DecidableEq
def Lead.toIdx : Lead → Int
  | .LatOrNorthing => 0
  | .LonOrEasting => 1

structure Side where
  lead : Gen.proj_iso.Lead
  geographic : Bool
deriving Inhabited, Repr, DecidableEq

def Side.VERTICAL {α : Type} [Num α] : Gen.proj_iso.Side :=
  ({ lead := Gen.proj_iso.Lead.LonOrEasting, geographic := false } : Gen.proj_iso.Side)

def Side.in_pipeline_order {α : Type} [Num α] (self : Gen.proj_iso.Side) (coord : (Gen.engine.Coord α)) : (Gen.engine.Coord α) :=
  match self.lead with | Gen.proj_iso.Lead.LatOrNorthing => ({ x := coord.y, y := coord.x, z := coord.z, t := coord.t } : (Gen.engine.Coord α)) | Gen.proj_iso.Lead.LonOrEasting => coord

structure Times (α : Type) where
  point : (Option α)
  normalized : ((Option α) × (Option α))
deriving Inhabited

def format_year {α : Type} [Num α] (year : α) : String :=
  if ((Num.isFinite year) = true) ∧ (Num.eq (year - Num.trunc year) (0.0 : α)) then "{year:.0}" else "{year}"

def is_switched {α : Type} [Num α] (source : Gen.proj_iso.Side) (target : Gen.proj_iso.Side) : Bool :=
  #[source, target].any (fun (side : Gen.proj_iso.Side) => decide (side.lead = Gen.proj_iso.Lead.LatOrNorthing))

def step_error {α : Type} [Num α] (error : Gen.proj.raw.PairError) : Gen.engine.TransformError :=
  match error with | Gen.proj.raw.PairError.Step error => error | Gen.proj.raw.PairError.NoOperation => Gen.engine.TransformError.OutsideGrid

end Gen.proj_iso

end ProjModel
