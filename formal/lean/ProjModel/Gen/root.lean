-- Written by formal/extract from src/lib.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.outside.s00
import ProjModel.Gen.projdb.s01
import ProjModel.Gen.simd

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.root.AVX512_COMPILED {α : Type} [Num α] : Bool :=
  false

@[nospecialize] def Gen.root.batch_path {α : Type} [Num α] : String :=
  match Gen.simd.batch_path (α := α) with | "avx512" => "avx512" | "avx2" => "avx2" | "neon" => "neon" | _ => "portable"

@[nospecialize] def Gen.root.embedded_proj_db {α : Type} [Num α] : (Except String (Gen.outside.Connection α)) :=
  Except.mapError (fun (error : Gen.projdb.DbFail) => (Gen.projdb.DbFail.fmt (α := α) error "").toOption.getD "") (Gen.projdb.read_only_connection (α := α))

@[noinline, nospecialize] def Gen.root.system_data_directory.hit {α : Type} [Num α] : (Option String) :=
  dbgTrace "opaque system_data_directory" fun _ => default
@[implemented_by Gen.root.system_data_directory.hit] opaque Gen.root.system_data_directory {α : Type} [Num α] : (Option String)

end ProjModel
