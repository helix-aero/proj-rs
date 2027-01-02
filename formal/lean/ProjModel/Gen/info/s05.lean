-- Written by formal/extract from src/info.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.info.s00
import ProjModel.Gen.network.s04
import ProjModel.Gen.proj.s00

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.info.file_init_info {α : Type} [Num α] (name : String) (path : String) : Gen.info.InitInfo := Id.run do
  let mut info := ({ name := name, filename := some path, origin := "Unknown", version := "Unknown", lastupdate := "Unknown" } : Gen.info.InitInfo)
  let section' := ((Gen.network.read_file (α := α)) path).toOption.bind (fun (bytes : (Array Int)) => (Gen.info.section_text (α := α)) bytes "metadata")
  match section' with
  | some section''1 =>
    match (Gen.info.parameter (α := α)) section''1 "origin" with
    | some origin =>
      info := ({ info with origin := origin } : Gen.info.InitInfo)
    | _ =>
      pure ()
    match (Gen.info.parameter (α := α)) section''1 "version" with
    | some version =>
      info := ({ info with version := version } : Gen.info.InitInfo)
    | _ =>
      pure ()
    match (Gen.info.parameter (α := α)) section''1 "lastupdate" with
    | some lastupdate =>
      info := ({ info with lastupdate := lastupdate } : Gen.info.InitInfo)
    | _ =>
      pure ()
  | _ =>
    pure ()
  return info

@[nospecialize] def Gen.info.library_info {α : Type} [Num α] : Gen.proj.Info :=
  (Gen.proj.port_info (α := α)) (Gen.network.default_searchpath (α := α))

end ProjModel
