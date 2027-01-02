-- Written by formal/extract from src/projections/gridshift/geotiff/ifd.rs. Do not edit.
import ProjModel.World

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

inductive Gen.projections.gridshift.geotiff.ifd.IfdFail where
  | Invalid
  | NotLazy
deriving Inhabited, Repr, DecidableEq
def Gen.projections.gridshift.geotiff.ifd.IfdFail.toIdx : Gen.projections.gridshift.geotiff.ifd.IfdFail → Int
  | .Invalid => 0
  | .NotLazy => 1

@[nospecialize] def Gen.projections.gridshift.geotiff.ifd.IfdFail.from_Unit {α : Type} [Num α] (p'0 : Unit) : Gen.projections.gridshift.geotiff.ifd.IfdFail := Id.run do
  let () := p'0
  return Gen.projections.gridshift.geotiff.ifd.IfdFail.Invalid

@[nospecialize] def Gen.projections.gridshift.geotiff.ifd.supported_sample {α : Type} [Num α] (format : Int) (bits : Int) : Bool :=
  match (format, bits) with | (1, 16) | (1, 32) | (2, 16) | (2, 32) | (3, 32) | (3, 64) => true | _ => false

end ProjModel
