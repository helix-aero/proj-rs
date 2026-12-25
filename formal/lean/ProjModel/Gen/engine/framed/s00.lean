-- Written by formal/extract from src/projections/framed.rs. Do not edit.
import ProjModel.World

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.engine.framed.BARE {α : Type} [Num α] : (Array String) :=
  #["hgridshift", "vgridshift", "gridshift", "xyzgridshift", "deformation", "defmodel", "topocentric"]

end ProjModel
