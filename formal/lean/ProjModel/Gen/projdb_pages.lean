-- Written by formal/extract from src/projdb_pages.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.outside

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

opaque Gen.projdb_pages.inflate_whole {α : Type} [Num α] (a0 : (Array Int)) (a1 : (Array Int)) : ((Option Unit) × (Array Int))

opaque Gen.projdb_pages.locate {α : Type} [Num α] (a0 : (Array Int)) : (Option (Gen.outside.File × Int))

opaque Gen.projdb_pages.read_u32 {α : Type} [Num α] (a0 : (Array Int)) (a1 : Int) : (Option Int)

opaque Gen.projdb_pages.unfilter {α : Type} [Num α] (a0 : Int) (a1 : (Array Int)) (a2 : (Array Int)) : ((Option Unit) × (Array Int))

end ProjModel
