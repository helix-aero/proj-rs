-- Written by formal/extract from src/projections/sterea_batch.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.outside.s00
import ProjModel.Gen.outside.s02

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.projections.sterea.sterea_batch.vector.srat {α : Type} [Num α] (tok : Gen.outside.PacketToken) (esinp : (Gen.outside.Packet α)) (ratexp : α) : (Gen.outside.Packet α) :=
  (let one := (Gen.outside.Packet.splat (α := α)) tok (1.0 : α); Gen.outside.Packet.powf (α := α) (Gen.outside.Packet.div (α := α) (Gen.outside.Packet.sub (α := α) one esinp) (Gen.outside.Packet.add (α := α) one esinp)) ((Gen.outside.Packet.splat (α := α)) tok ratexp))

end ProjModel
