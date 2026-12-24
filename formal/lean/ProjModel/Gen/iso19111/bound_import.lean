-- Written by formal/extract from src/iso19111/bound_import.rs. Do not edit.
import ProjModel.Base
import ProjModel.Gen.iso19111.projstring

set_option linter.unusedVariables false
set_option maxRecDepth 100000

namespace ProjModel

namespace Gen.iso19111.bound_import

inductive EllipsoidalCsKind where
  | LatitudeLongitude
  | LongitudeLatitudeHeight
deriving Inhabited, Repr, DecidableEq
def EllipsoidalCsKind.toIdx : EllipsoidalCsKind → Int
  | .LatitudeLongitude => 0
  | .LongitudeLatitudeHeight => 1

def LINEAR_UNITS {α : Type} [Num α] : (Array (String × α × String × Int)) :=
  #[("mm", (0.001 : α), "millimetre", (1025 : Int)), ("cm", (0.01 : α), "centimetre", (1033 : Int)), ("m", (1.0 : α), "metre", (9001 : Int)), ("meter", (1.0 : α), "metre", (9001 : Int)), ("metre", (1.0 : α), "metre", (9001 : Int)), ("ft", (0.3048 : α), "foot", (9002 : Int)),
    ("us-ft", (0.3048006096012192 : α), "US survey foot", (9003 : Int)), ("fath", (1.8288 : α), "fathom", (9014 : Int)), ("kmi", (1852.0 : α), "nautical mile", (9030 : Int)), ("us-ch", (20.11684023368047 : α), "US survey chain", (9033 : Int)), ("us-mi", (1609.347218694437 : α), "US survey mile", (9035 : Int)), ("km", (1000.0 : α), "kilometre", (9036 : Int)),
    ("ind-ft", (0.30479841 : α), "Indian foot (1937)", (9081 : Int)), ("ind-yd", (0.91439523 : α), "Indian yard (1937)", (9085 : Int)), ("mi", (1609.344 : α), "Statute mile", (9093 : Int)), ("yd", (0.9144 : α), "yard", (9096 : Int)), ("ch", (20.1168 : α), "chain", (9097 : Int)), ("link", (0.201168 : α), "link", (9098 : Int)),
    ("dm", (0.1 : α), "decimetre", (0 : Int)), ("in", (0.0254 : α), "inch", (0 : Int)), ("us-in", (0.025400050800101 : α), "US survey inch", (0 : Int)), ("us-yd", (0.914401828803658 : α), "US survey yard", (0 : Int)), ("ind-ch", (20.11669506 : α), "Indian chain", (0 : Int))]

def has_vertical_unit {α : Type} [Num α] (tokens : (Array (String × String))) : Bool :=
  (!(((Gen.iso19111.projstring.token (α := α)) tokens "vunits").isEmpty)) || (!(((Gen.iso19111.projstring.token (α := α)) tokens "vto_meter").isEmpty))

end Gen.iso19111.bound_import

end ProjModel
