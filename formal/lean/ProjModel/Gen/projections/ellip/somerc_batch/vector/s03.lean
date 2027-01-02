-- Written by formal/extract from src/projections/somerc_batch.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.outside.s00
import ProjModel.Gen.outside.s02

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.projections.ellip.somerc_batch.vector.isometric {α : Type} [Num α] (tok : Gen.outside.PacketToken) (phi : (Gen.outside.Packet α)) : (Gen.outside.Packet α) :=
  Gen.outside.Packet.log (α := α) (Gen.outside.Packet.tan (α := α) (Gen.outside.Packet.add (α := α) ((Gen.outside.Packet.splat (α := α)) tok (Rs.fracPi4 : α)) (Gen.outside.Packet.mul (α := α) ((Gen.outside.Packet.splat (α := α)) tok (0.5 : α)) phi)))

@[nospecialize] def Gen.projections.ellip.somerc_batch.vector.log_ratio {α : Type} [Num α] (tok : Gen.outside.PacketToken) (sp : (Gen.outside.Packet α)) : (Gen.outside.Packet α) :=
  (let one := (Gen.outside.Packet.splat (α := α)) tok (1.0 : α); Gen.outside.Packet.log (α := α) (Gen.outside.Packet.div (α := α) (Gen.outside.Packet.add (α := α) one sp) (Gen.outside.Packet.sub (α := α) one sp)))

end ProjModel
