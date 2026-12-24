-- Written by formal/extract from src/projdb_pages.rs. Do not edit.
import ProjModel.Text

set_option linter.unusedVariables false
set_option maxRecDepth 100000

namespace ProjModel

namespace Gen.projdb_pages

def DICTIONARY {α : Type} [Num α] : Int :=
  (8192 : Int)

def HEADER {α : Type} [Num α] : Int :=
  (32 : Int)

def MAGIC {α : Type} [Num α] : (Array Int) :=
  #[(80 : Int), (82 : Int), (74 : Int), (50 : Int)]

def PAGE {α : Type} [Num α] : Int :=
  (4096 : Int)

def READY {α : Type} [Num α] : Int :=
  (8 : Int)

def STREAM {α : Type} [Num α] : Int :=
  (5120 : Int)

end Gen.projdb_pages

end ProjModel
