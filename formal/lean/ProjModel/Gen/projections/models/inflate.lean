-- Written by formal/extract from src/projections/models/inflate.rs. Do not edit.
import ProjModel.Text

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

structure Gen.projections.models.inflate.Bits where
  data : (Array Int)
  pos : Int
  acc : Int
  bits : Int
deriving Inhabited, Repr, DecidableEq

def Gen.projections.models.inflate.Bits.new {α : Type} [Num α] (data : (Array Int)) : Gen.projections.models.inflate.Bits :=
  ({ data := data, pos := (0 : Int), acc := (0 : Int), bits := (0 : Int) } : Gen.projections.models.inflate.Bits)

def Gen.projections.models.inflate.Bits.pull {α : Type} [Num α] (self : Gen.projections.models.inflate.Bits) (n : Int) : ((Option Int) × Gen.projections.models.inflate.Bits) := Id.run do
  let mut self := self
  for _ in [0:Rs.loopFuel] do
    if ¬ (self.bits < n) then break
    let some t'1 := Rs.getO self.data self.pos
      | return (none, self)
    let byte := t'1
    self := ({ self with pos := self.pos + (1 : Int) } : Gen.projections.models.inflate.Bits)
    self := ({ self with acc := Rs.bitOr self.acc (Rs.shl byte self.bits) } : Gen.projections.models.inflate.Bits)
    self := ({ self with bits := self.bits + (8 : Int) } : Gen.projections.models.inflate.Bits)
  let mask := if n = (32 : Int) then ((2 ^ 32 - 1) : Int) else ((Rs.shl (1 : Int) n) - (1 : Int))
  let out := Rs.bitAnd self.acc mask
  self := ({ self with acc := Rs.shr self.acc n } : Gen.projections.models.inflate.Bits)
  self := ({ self with bits := self.bits - n } : Gen.projections.models.inflate.Bits)
  return (some out, self)

def Gen.projections.models.inflate.DIST_BASE {α : Type} [Num α] : (Array Int) :=
  #[(1 : Int), (2 : Int), (3 : Int), (4 : Int), (5 : Int), (7 : Int),
    (9 : Int), (13 : Int), (17 : Int), (25 : Int), (33 : Int), (49 : Int),
    (65 : Int), (97 : Int), (129 : Int), (193 : Int), (257 : Int), (385 : Int),
    (513 : Int), (769 : Int), (1025 : Int), (1537 : Int), (2049 : Int), (3073 : Int),
    (4097 : Int), (6145 : Int), (8193 : Int), (12289 : Int), (16385 : Int), (24577 : Int)]

def Gen.projections.models.inflate.DIST_EXTRA {α : Type} [Num α] : (Array Int) :=
  #[(0 : Int), (0 : Int), (0 : Int), (0 : Int), (1 : Int), (1 : Int),
    (2 : Int), (2 : Int), (3 : Int), (3 : Int), (4 : Int), (4 : Int),
    (5 : Int), (5 : Int), (6 : Int), (6 : Int), (7 : Int), (7 : Int),
    (8 : Int), (8 : Int), (9 : Int), (9 : Int), (10 : Int), (10 : Int),
    (11 : Int), (11 : Int), (12 : Int), (12 : Int), (13 : Int), (13 : Int)]

structure Gen.projections.models.inflate.Huff where
  count : (Array Int)
  symbol : (Array Int)
deriving Inhabited, Repr, DecidableEq

def Gen.projections.models.inflate.LEN_BASE {α : Type} [Num α] : (Array Int) :=
  #[(3 : Int), (4 : Int), (5 : Int), (6 : Int), (7 : Int), (8 : Int),
    (9 : Int), (10 : Int), (11 : Int), (13 : Int), (15 : Int), (17 : Int),
    (19 : Int), (23 : Int), (27 : Int), (31 : Int), (35 : Int), (43 : Int),
    (51 : Int), (59 : Int), (67 : Int), (83 : Int), (99 : Int), (115 : Int),
    (131 : Int), (163 : Int), (195 : Int), (227 : Int), (258 : Int)]

def Gen.projections.models.inflate.LEN_EXTRA {α : Type} [Num α] : (Array Int) :=
  #[(0 : Int), (0 : Int), (0 : Int), (0 : Int), (0 : Int), (0 : Int),
    (0 : Int), (0 : Int), (1 : Int), (1 : Int), (1 : Int), (1 : Int),
    (2 : Int), (2 : Int), (2 : Int), (2 : Int), (3 : Int), (3 : Int),
    (3 : Int), (3 : Int), (4 : Int), (4 : Int), (4 : Int), (4 : Int),
    (5 : Int), (5 : Int), (5 : Int), (5 : Int), (0 : Int)]

def Gen.projections.models.inflate.MAX_BITS {α : Type} [Num α] : Int :=
  (15 : Int)

def Gen.projections.models.inflate.MAX_OUT {α : Type} [Num α] : Int :=
  ((32 : Int) * (1024 : Int)) * (1024 : Int)

def Gen.projections.models.inflate.ORDER {α : Type} [Num α] : (Array Int) :=
  #[(16 : Int), (17 : Int), (18 : Int), (0 : Int), (8 : Int), (7 : Int),
    (9 : Int), (6 : Int), (10 : Int), (5 : Int), (11 : Int), (4 : Int),
    (12 : Int), (3 : Int), (13 : Int), (2 : Int), (14 : Int), (1 : Int),
    (15 : Int)]

end ProjModel
