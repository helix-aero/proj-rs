-- Written by formal/extract from src/projections/models/inflate.rs. Do not edit.
import ProjModel.Base

set_option linter.unusedVariables false
set_option maxRecDepth 100000

namespace ProjModel

namespace Gen.projections.models.inflate

structure Bits where
  data : (Array Int)
  pos : Int
  acc : Int
  bits : Int
deriving Inhabited, Repr, DecidableEq

def Bits.new {α : Type} [Num α] (data : (Array Int)) : Gen.projections.models.inflate.Bits :=
  ({ data := data, pos := (0 : Int), acc := (0 : Int), bits := (0 : Int) } : Gen.projections.models.inflate.Bits)

def DIST_BASE {α : Type} [Num α] : (Array Int) :=
  #[(1 : Int), (2 : Int), (3 : Int), (4 : Int), (5 : Int), (7 : Int),
    (9 : Int), (13 : Int), (17 : Int), (25 : Int), (33 : Int), (49 : Int),
    (65 : Int), (97 : Int), (129 : Int), (193 : Int), (257 : Int), (385 : Int),
    (513 : Int), (769 : Int), (1025 : Int), (1537 : Int), (2049 : Int), (3073 : Int),
    (4097 : Int), (6145 : Int), (8193 : Int), (12289 : Int), (16385 : Int), (24577 : Int)]

def DIST_EXTRA {α : Type} [Num α] : (Array Int) :=
  #[(0 : Int), (0 : Int), (0 : Int), (0 : Int), (1 : Int), (1 : Int),
    (2 : Int), (2 : Int), (3 : Int), (3 : Int), (4 : Int), (4 : Int),
    (5 : Int), (5 : Int), (6 : Int), (6 : Int), (7 : Int), (7 : Int),
    (8 : Int), (8 : Int), (9 : Int), (9 : Int), (10 : Int), (10 : Int),
    (11 : Int), (11 : Int), (12 : Int), (12 : Int), (13 : Int), (13 : Int)]

structure Huff where
  count : (Array Int)
  symbol : (Array Int)
deriving Inhabited, Repr, DecidableEq

def LEN_BASE {α : Type} [Num α] : (Array Int) :=
  #[(3 : Int), (4 : Int), (5 : Int), (6 : Int), (7 : Int), (8 : Int),
    (9 : Int), (10 : Int), (11 : Int), (13 : Int), (15 : Int), (17 : Int),
    (19 : Int), (23 : Int), (27 : Int), (31 : Int), (35 : Int), (43 : Int),
    (51 : Int), (59 : Int), (67 : Int), (83 : Int), (99 : Int), (115 : Int),
    (131 : Int), (163 : Int), (195 : Int), (227 : Int), (258 : Int)]

def LEN_EXTRA {α : Type} [Num α] : (Array Int) :=
  #[(0 : Int), (0 : Int), (0 : Int), (0 : Int), (0 : Int), (0 : Int),
    (0 : Int), (0 : Int), (1 : Int), (1 : Int), (1 : Int), (1 : Int),
    (2 : Int), (2 : Int), (2 : Int), (2 : Int), (3 : Int), (3 : Int),
    (3 : Int), (3 : Int), (4 : Int), (4 : Int), (4 : Int), (4 : Int),
    (5 : Int), (5 : Int), (5 : Int), (5 : Int), (0 : Int)]

def MAX_BITS {α : Type} [Num α] : Int :=
  (15 : Int)

def MAX_OUT {α : Type} [Num α] : Int :=
  ((32 : Int) * (1024 : Int)) * (1024 : Int)

def ORDER {α : Type} [Num α] : (Array Int) :=
  #[(16 : Int), (17 : Int), (18 : Int), (0 : Int), (8 : Int), (7 : Int),
    (9 : Int), (6 : Int), (10 : Int), (5 : Int), (11 : Int), (4 : Int),
    (12 : Int), (3 : Int), (13 : Int), (2 : Int), (14 : Int), (1 : Int),
    (15 : Int)]

end Gen.projections.models.inflate

end ProjModel
