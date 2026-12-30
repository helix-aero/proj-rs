-- Written by formal/extract from formal/extract/model/outside.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.grid_file.s03
import ProjModel.Gen.outside.s00
import ProjModel.Gen.simd.math.s01
import ProjModel.Gen.simd.math.s03

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.outside.whole_file {α : Type} [Num α] (file : (Gen.grid_file.GridFile α)) : (Except Unit (Array Int)) :=
  match file with | Gen.grid_file.GridFile.Local local' => Except.mapError (fun (_ : Gen.outside.IoError) => ()) ((Gen.outside.read (α := α)) local'.path) | _ => .error ()

@[nospecialize] def Gen.outside.Packet.sinh {α : Type} [Num α] (self : (Gen.outside.Packet α)) : (Gen.outside.Packet α) :=
  (let k := fun value => Gen.outside.Packet.splat_like (α := α) self value; let ax := Gen.outside.Packet.abs (α := α) self; let fast := Gen.outside.Packet.lt (α := α) ax (k (700.0 : α)); let a := (Gen.outside.Packet.select (α := α)) fast ax (k (1.0 : α)); let small := Gen.outside.Packet.lt (α := α) a (k (0.5 : α)); let value := if (Gen.outside.PacketMask.all (α := α) small) = true then ((Gen.simd.math.sinh_series (α := α)) a) else (if ¬ ((Gen.outside.PacketMask.any (α := α) small) = true) then ((Gen.simd.math.sinh_exponential (α := α)) a) else ((Gen.outside.Packet.select (α := α)) small ((Gen.simd.math.sinh_series (α := α)) a) ((Gen.simd.math.sinh_exponential (α := α)) a))); (Gen.simd.math.patch (α := α)) self (Gen.outside.Packet.copysign (α := α) value self) (Gen.outside.PacketMask.not (α := α) fast) (fun (x : α) => Num.sinh x))

end ProjModel
