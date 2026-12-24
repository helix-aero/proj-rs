-- Written by formal/extract from src/angle.rs. Do not edit.
import ProjModel.Text

set_option linter.unusedVariables false
set_option maxRecDepth 100000

namespace ProjModel

namespace Gen.angle

def adjlon {α : Type} [Num α] (lon : α) : α := Id.run do
  let mut lon := lon
  if (Num.abs lon) < ((Num.pi : α) + (1.0e-12 : α)) then
    return lon
  lon := lon + (Num.pi : α)
  lon := lon - ((Rs.tau : α) * (Num.floor (lon / (Rs.tau : α))))
  lon := lon - (Num.pi : α)
  return lon

end Gen.angle

end ProjModel
