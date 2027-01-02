-- Written by formal/extract from src/datadir.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.datadir.s00
import ProjModel.Gen.datadir.s01
import ProjModel.Gen.network.s02
import ProjModel.Gen.outside.s00

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.datadir.Lookup.hermetic' {α : Type} [Num α] (ctx : (Gen.network.GridContext α)) : Gen.datadir.Lookup :=
  ({ home := none, finder := Gen.network.GridContext.finder (α := α) ctx, search_paths := Gen.network.GridContext.added_search_paths (α := α) ctx, user_dir := Gen.network.GridContext.writable_directory (α := α) ctx, proj_data := none, relative_share := none, compiled := none, hermetic := true } : Gen.datadir.Lookup)

@[nospecialize] def Gen.datadir.Lookup.of {α : Type} [Num α] (ctx : (Gen.network.GridContext α)) : Gen.datadir.Lookup := Id.run do
  if (Gen.network.GridContext.is_hermetic (α := α) ctx) = true then
    return (Gen.datadir.Lookup.hermetic' (α := α)) ctx
  let user_dir := if ((Gen.network.GridContext.has_explicit_user_directory (α := α) ctx) || (!(Gen.datadir.skip_user_directory (α := α)))) then some (Gen.network.GridContext.cache_directory (α := α) ctx) else none
  let proj_data := Gen.datadir.proj_data_env (α := α)
  let (relative_share, compiled) := if proj_data.isSome = true then (none, none) else (Option.map (fun (x__ : String) => x__) (Gen.datadir.relative_share_proj (α := α)), Option.map (fun x => x) (Gen.datadir.compiled_data_dir (α := α)))
  return ({ home := (Gen.outside.var_os (α := α)) "HOME", finder := Gen.network.GridContext.finder (α := α) ctx, search_paths := Gen.network.GridContext.added_search_paths (α := α) ctx, user_dir := user_dir, proj_data := proj_data, relative_share := relative_share, compiled := compiled, hermetic := false } : Gen.datadir.Lookup)

end ProjModel
