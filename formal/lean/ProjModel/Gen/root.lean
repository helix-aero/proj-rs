-- Written by formal/extract from src/lib.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.datadir.s00
import ProjModel.Gen.outside.s00
import ProjModel.Gen.projdb.s01
import ProjModel.Gen.simd.s02

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.root.AVX512_COMPILED {α : Type} [Num α] : Bool :=
  false

@[nospecialize] def Gen.root.VERSION {α : Type} [Num α] : String :=
  (Rs.World.builtWith "CARGO_PKG_VERSION").getD ""

@[nospecialize] def Gen.root.batch_path {α : Type} [Num α] : String :=
  match Gen.simd.batch_path (α := α) with | "avx512" => "avx512" | "avx2" => "avx2" | "neon" => "neon" | _ => "portable"

@[nospecialize] def Gen.root.embedded_proj_db {α : Type} [Num α] : (Except String (Gen.outside.Connection α)) :=
  Except.mapError (fun (error : Gen.projdb.DbFail) => (Gen.projdb.DbFail.fmt (α := α) error "").toOption.getD "") (Gen.projdb.read_only_connection (α := α))

@[nospecialize] def Gen.root.system_data_directory {α : Type} [Num α] : (Option String) :=
  (Option.map (fun (x__ : String) => x__) (Gen.datadir.relative_share_proj (α := α))).or (Option.map (fun x => x) (Gen.datadir.compiled_data_dir (α := α)))

end ProjModel
