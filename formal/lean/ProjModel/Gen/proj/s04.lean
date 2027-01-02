-- Written by formal/extract from src/proj.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.network_download.s03
import ProjModel.Gen.proj.s00
import ProjModel.Gen.proj.s01
import ProjModel.Gen.proj.s03

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.proj.ProjBuilder.download_file {α : Type} [Num α] (self : (Gen.proj.ProjBuilder α)) (name : String) (ttl : Gen.proj.TtlSetting) (progress : (Option ((Gen.proj.ProjBuilder α) → α → Bool))) : (Except Gen.proj.ProjError Unit) :=
  (let report := fun (fraction : α) => match progress with | some callback => callback self fraction | none => true; (Gen.network_download.download (α := α)) self.net name ttl report)

@[nospecialize] def Gen.proj.ProjBuilder.is_download_needed {α : Type} [Num α] (self : (Gen.proj.ProjBuilder α)) (name : String) (ttl : Gen.proj.TtlSetting) : (Except Gen.proj.ProjError Bool) :=
  (Gen.network_download.is_download_needed (α := α)) self.net name ttl

end ProjModel
