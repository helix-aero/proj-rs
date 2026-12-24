-- Written by formal/extract from src/projdb_pages.rs. Do not edit.
import ProjModel.Text

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

def Gen.projdb_pages.DICTIONARY {α : Type} [Num α] : Int :=
  (8192 : Int)

def Gen.projdb_pages.HEADER {α : Type} [Num α] : Int :=
  (32 : Int)

def Gen.projdb_pages.MAGIC {α : Type} [Num α] : (Array Int) :=
  #[(80 : Int), (82 : Int), (74 : Int), (50 : Int)]

def Gen.projdb_pages.PAGE {α : Type} [Num α] : Int :=
  (4096 : Int)

def Gen.projdb_pages.READY {α : Type} [Num α] : Int :=
  (8 : Int)

def Gen.projdb_pages.STREAM {α : Type} [Num α] : Int :=
  (5120 : Int)

end ProjModel
