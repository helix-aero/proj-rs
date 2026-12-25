-- Written by formal/extract from src/iso19111/metadata.rs. Do not edit.
import ProjModel.World

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

structure Gen.iso19111.metadata.Citation where
  title : (Option String)
deriving Inhabited, Repr, DecidableEq

@[nospecialize] def Gen.iso19111.metadata.Citation.new {α : Type} [Num α] (title : String) : Gen.iso19111.metadata.Citation :=
  ({ title := some title } : Gen.iso19111.metadata.Citation)

@[nospecialize] def Gen.iso19111.metadata.Citation.title' {α : Type} [Num α] (self : Gen.iso19111.metadata.Citation) : (Option String) :=
  self.title

end ProjModel
