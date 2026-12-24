-- Written by formal/extract from src/projections/models/inflate.rs. Do not edit.
import ProjModel.World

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

structure Gen.projections.models.inflate.Huff where
  count : (Array Int)
  symbol : (Array Int)
deriving Inhabited, Repr, DecidableEq

def Gen.projections.models.inflate.MAX_BITS {α : Type} [Num α] : Int :=
  (15 : Int)

def Gen.projections.models.inflate.Bits.decode {α : Type} [Num α] (self : Gen.projections.models.inflate.Bits) (huff : Gen.projections.models.inflate.Huff) : ((Option Int) × Gen.projections.models.inflate.Bits) := Id.run do
  let mut self := self
  let mut code := (0 : Int)
  let mut first := (0 : Int)
  let mut index := (0 : Int)
  for len in Rs.rangeI (1 : Int) ((Gen.projections.models.inflate.MAX_BITS (α := α) : Int) + 1) do
    let (t'1, t'2) := Gen.projections.models.inflate.Bits.pull (α := α) self (1 : Int)
    self := t'2
    let some t'3 := t'1
      | return (none, self)
    code := Rs.bitOr code t'3
    let count := Rs.idx huff.count len
    if code < (first + count) then
      let some t'4 := (if 0 ≤ (code - first) ∧ (code - first) ≤ (2 ^ 64 - 1) then Except.ok (code - first) else Except.error ()).toOption
        | return (none, self)
      let slot := index + t'4
      return (Rs.getO huff.symbol slot, self)
    let some t'5 := (if 0 ≤ count ∧ count ≤ (2 ^ 64 - 1) then Except.ok count else Except.error ()).toOption
      | return (none, self)
    index := index + t'5
    first := Rs.shl (first + count) (1 : Int)
    code := Rs.shl code (1 : Int)
  return (none, self)

def Gen.projections.models.inflate.ORDER {α : Type} [Num α] : (Array Int) :=
  #[(16 : Int), (17 : Int), (18 : Int), (0 : Int), (8 : Int), (7 : Int),
    (9 : Int), (6 : Int), (10 : Int), (5 : Int), (11 : Int), (4 : Int),
    (12 : Int), (3 : Int), (13 : Int), (2 : Int), (14 : Int), (1 : Int),
    (15 : Int)]

def Gen.projections.models.inflate.construct {α : Type} [Num α] (lengths : (Array Int)) : (Option Gen.projections.models.inflate.Huff) := do
  let mut count := Array.replicate (Int.toNat ((Gen.projections.models.inflate.MAX_BITS (α := α) : Int) + (1 : Int))) (0 : Int)
  for length in lengths do
    if length > (Gen.projections.models.inflate.MAX_BITS (α := α) : Int) then
      return (← none)
    let t'1 ← Rs.checkedI 0 (2 ^ 16 - 1) ((Rs.idx count length) + (1 : Int))
    count := Rs.setIdx count length t'1
  if (Rs.idx count (0 : Int)) = (Int.ofNat lengths.size) then
    return (← some ({ count := count, symbol := #[] } : Gen.projections.models.inflate.Huff))
  let mut left := (1 : Int)
  for len in Rs.rangeI (1 : Int) ((Gen.projections.models.inflate.MAX_BITS (α := α) : Int) + 1) do
    left := Rs.shl left (1 : Int)
    left := left - (Rs.idx count len)
    if left < (0 : Int) then
      return (← none)
  let mut offs := Array.replicate (Int.toNat ((Gen.projections.models.inflate.MAX_BITS (α := α) : Int) + (1 : Int))) (0 : Int)
  for len in Rs.rangeI (1 : Int) (Gen.projections.models.inflate.MAX_BITS (α := α) : Int) do
    offs := Rs.setIdx offs (len + (1 : Int)) ((Rs.idx offs len) + (Rs.idx count len))
  let mut symbol := Array.replicate (Int.toNat ((Int.ofNat lengths.size) - (Rs.idx count (0 : Int)))) (0 : Int)
  for (index, length) in lengths.mapIdx fun k x => ((k : Int), x) do
    if length ≠ (0 : Int) then
      let slot := Rs.idx offs length
      offs := Rs.setIdx offs length (slot + (1 : Int))
      let t'2 ← (if 0 ≤ index ∧ index ≤ (2 ^ 16 - 1) then Except.ok index else Except.error ()).toOption
      let code := t'2
      let t'3 ← Rs.getO symbol slot
      let t'4 := code
      let t'5 ← Rs.getO symbol slot
      let t'7 := slot
      symbol := Rs.setIdx symbol t'7 t'4
  some ({ count := count, symbol := symbol } : Gen.projections.models.inflate.Huff)

def Gen.projections.models.inflate.dynamic_pair {α : Type} [Num α] (bits : Gen.projections.models.inflate.Bits) : ((Option (Gen.projections.models.inflate.Huff × Gen.projections.models.inflate.Huff)) × Gen.projections.models.inflate.Bits) := Id.run do
  let mut bits := bits
  let (t'1, t'2) := Gen.projections.models.inflate.Bits.pull (α := α) bits (5 : Int)
  bits := t'2
  let some t'3 := t'1
    | return (none, bits)
  let (t'4, t'5) := Gen.projections.models.inflate.Bits.pull (α := α) bits (5 : Int)
  bits := t'5
  let some t'6 := t'4
    | return (none, bits)
  let some t'7 := (if 0 ≤ (t'6 + (257 : Int)) ∧ (t'6 + (257 : Int)) ≤ (2 ^ 64 - 1) then Except.ok (t'6 + (257 : Int)) else Except.error ()).toOption
    | return (none, bits)
  let n_lit := t'7
  let (t'8, t'9) := Gen.projections.models.inflate.Bits.pull (α := α) bits (5 : Int)
  bits := t'9
  let some t'10 := t'8
    | return (none, bits)
  let (t'11, t'12) := Gen.projections.models.inflate.Bits.pull (α := α) bits (5 : Int)
  bits := t'12
  let some t'13 := t'11
    | return (none, bits)
  let some t'14 := (if 0 ≤ (t'13 + (1 : Int)) ∧ (t'13 + (1 : Int)) ≤ (2 ^ 64 - 1) then Except.ok (t'13 + (1 : Int)) else Except.error ()).toOption
    | return (none, bits)
  let n_dist := t'14
  let (t'15, t'16) := Gen.projections.models.inflate.Bits.pull (α := α) bits (4 : Int)
  bits := t'16
  let some t'17 := t'15
    | return (none, bits)
  let (t'18, t'19) := Gen.projections.models.inflate.Bits.pull (α := α) bits (4 : Int)
  bits := t'19
  let some t'20 := t'18
    | return (none, bits)
  let some t'21 := (if 0 ≤ (t'20 + (4 : Int)) ∧ (t'20 + (4 : Int)) ≤ (2 ^ 64 - 1) then Except.ok (t'20 + (4 : Int)) else Except.error ()).toOption
    | return (none, bits)
  let n_code := t'21
  if ((n_lit > (286 : Int)) ∨ (n_dist > (30 : Int))) ∨ (n_code > (19 : Int)) then
    return (none, bits)
  let mut code_len := Array.replicate (Int.toNat (19 : Int)) (0 : Int)
  for index in Rs.rangeI (0 : Int) n_code do
    let (t'22, t'23) := Gen.projections.models.inflate.Bits.pull (α := α) bits (3 : Int)
    bits := t'23
    let some t'24 := t'22
      | return (none, bits)
    let (t'25, t'26) := Gen.projections.models.inflate.Bits.pull (α := α) bits (3 : Int)
    bits := t'26
    let some t'27 := t'25
      | return (none, bits)
    let some t'28 := (if 0 ≤ t'27 ∧ t'27 ≤ (2 ^ 16 - 1) then Except.ok t'27 else Except.error ()).toOption
      | return (none, bits)
    code_len := Rs.setIdx code_len (Rs.idx (Gen.projections.models.inflate.ORDER (α := α) : (Array Int)) index) t'28
  let some t'29 := (Gen.projections.models.inflate.construct (α := α)) code_len
    | return (none, bits)
  let coder := t'29
  let mut lengths := Array.replicate (Int.toNat (n_lit + n_dist)) (0 : Int)
  let mut index := (0 : Int)
  for _ in [0:Rs.loopFuel] do
    if ¬ (index < (Int.ofNat lengths.size)) then break
    let (t'30, t'31) := Gen.projections.models.inflate.Bits.decode (α := α) bits coder
    bits := t'31
    let some t'32 := t'30
      | return (none, bits)
    let symbol := t'32
    let t'33 := symbol
    let part__34 := t'33
    if ((0 : Int) ≤ part__34 ∧ part__34 ≤ (15 : Int)) then
      lengths := Rs.setIdx lengths index symbol
      index := index + (1 : Int)
    else
      match t'33 with
      | 16 =>
        if index = (0 : Int) then
          return (none, bits)
        let (t'36, t'37) := Gen.projections.models.inflate.Bits.pull (α := α) bits (2 : Int)
        bits := t'37
        let some t'38 := t'36
          | return (none, bits)
        let (t'39, t'40) := Gen.projections.models.inflate.Bits.pull (α := α) bits (2 : Int)
        bits := t'40
        let some t'41 := t'39
          | return (none, bits)
        let some t'42 := (if 0 ≤ (t'41 + (3 : Int)) ∧ (t'41 + (3 : Int)) ≤ (2 ^ 64 - 1) then Except.ok (t'41 + (3 : Int)) else Except.error ()).toOption
          | return (none, bits)
        let run := t'42
        let previous := Rs.idx lengths (index - (1 : Int))
        for _ in Rs.rangeI (0 : Int) run do
          let some t'43 := Rs.getO lengths index
            | return (none, bits)
          let t'44 := previous
          let some t'45 := Rs.getO lengths index
            | return (none, bits)
          let t'47 := index
          lengths := Rs.setIdx lengths t'47 t'44
          index := index + (1 : Int)
      | 17 =>
        let (t'49, t'50) := Gen.projections.models.inflate.Bits.pull (α := α) bits (3 : Int)
        bits := t'50
        let some t'51 := t'49
          | return (none, bits)
        let (t'52, t'53) := Gen.projections.models.inflate.Bits.pull (α := α) bits (3 : Int)
        bits := t'53
        let some t'54 := t'52
          | return (none, bits)
        let some t'55 := (if 0 ≤ (t'54 + (3 : Int)) ∧ (t'54 + (3 : Int)) ≤ (2 ^ 64 - 1) then Except.ok (t'54 + (3 : Int)) else Except.error ()).toOption
          | return (none, bits)
        let run := t'55
        let some t'56 := Rs.checkedI 0 (2 ^ 64 - 1) (index + run)
          | return (none, bits)
        index := t'56
      | 18 =>
        let (t'58, t'59) := Gen.projections.models.inflate.Bits.pull (α := α) bits (7 : Int)
        bits := t'59
        let some t'60 := t'58
          | return (none, bits)
        let (t'61, t'62) := Gen.projections.models.inflate.Bits.pull (α := α) bits (7 : Int)
        bits := t'62
        let some t'63 := t'61
          | return (none, bits)
        let some t'64 := (if 0 ≤ (t'63 + (11 : Int)) ∧ (t'63 + (11 : Int)) ≤ (2 ^ 64 - 1) then Except.ok (t'63 + (11 : Int)) else Except.error ()).toOption
          | return (none, bits)
        let run := t'64
        let some t'65 := Rs.checkedI 0 (2 ^ 64 - 1) (index + run)
          | return (none, bits)
        index := t'65
      | _ =>
        return (none, bits)
  if index ≠ (Int.ofNat lengths.size) then
    return (none, bits)
  let some t'67 := (Gen.projections.models.inflate.construct (α := α)) (Rs.slice lengths (0 : Int) n_lit)
    | return (none, bits)
  let some t'68 := (Gen.projections.models.inflate.construct (α := α)) (Rs.slice lengths n_lit (Int.ofNat lengths.size))
    | return (none, bits)
  return (some (t'67, t'68), bits)

def Gen.projections.models.inflate.fixed_pair {α : Type} [Num α] : (Option (Gen.projections.models.inflate.Huff × Gen.projections.models.inflate.Huff)) := do
  let mut lit := Array.replicate (Int.toNat (288 : Int)) (0 : Int)
  for t'2 in Rs.rangeI 0 (Int.ofNat lit.size) do
    let index := t'2
    let t'5 := t'2
    lit := Rs.setIdx lit t'5 (let t'6 := index; (let part__7 := t'6; if ((0 : Int) ≤ part__7 ∧ part__7 ≤ (143 : Int)) then (8 : Int) else (let part__8 := t'6; if ((144 : Int) ≤ part__8 ∧ part__8 ≤ (255 : Int)) then (9 : Int) else (let part__9 := t'6; if ((256 : Int) ≤ part__9 ∧ part__9 ≤ (279 : Int)) then (7 : Int) else (match t'6 with | _ => (8 : Int))))))
  let dist := Array.replicate (Int.toNat (30 : Int)) (5 : Int)
  let t'10 ← (Gen.projections.models.inflate.construct (α := α)) lit
  let t'11 ← (Gen.projections.models.inflate.construct (α := α)) dist
  some (t'10, t'11)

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

def Gen.projections.models.inflate.MAX_OUT {α : Type} [Num α] : Int :=
  ((32 : Int) * (1024 : Int)) * (1024 : Int)

def Gen.projections.models.inflate.inflate_codes {α : Type} [Num α] (bits : Gen.projections.models.inflate.Bits) (lit : Gen.projections.models.inflate.Huff) (dist : Gen.projections.models.inflate.Huff) (out : (Array Int)) : ((Option Unit) × Gen.projections.models.inflate.Bits × (Array Int)) := Id.run do
  let mut bits := bits
  let mut out := out
  for _ in [0:Rs.loopFuel] do
    let (t'1, t'2) := Gen.projections.models.inflate.Bits.decode (α := α) bits lit
    bits := t'2
    let some t'3 := t'1
      | return (none, bits, out)
    let (t'4, t'5) := Gen.projections.models.inflate.Bits.decode (α := α) bits lit
    bits := t'5
    let some t'6 := t'4
      | return (none, bits, out)
    let symbol := t'6
    if symbol < (256 : Int) then
      let some t'7 := (if 0 ≤ symbol ∧ symbol ≤ (2 ^ 8 - 1) then Except.ok symbol else Except.error ()).toOption
        | return (none, bits, out)
      out := out.push t'7
    else
      if symbol = (256 : Int) then
        return (some (), bits, out)
      else
        let length_index := symbol - (257 : Int)
        let some t'8 := Rs.getO (Gen.projections.models.inflate.LEN_BASE (α := α) : (Array Int)) length_index
          | return (none, bits, out)
        let base := t'8
        let some t'9 := Rs.getO (Gen.projections.models.inflate.LEN_EXTRA (α := α) : (Array Int)) length_index
          | return (none, bits, out)
        let extra := t'9
        let (t'10, t'11) := Gen.projections.models.inflate.Bits.pull (α := α) bits extra
        bits := t'11
        let some t'12 := t'10
          | return (none, bits, out)
        let (t'13, t'14) := Gen.projections.models.inflate.Bits.pull (α := α) bits extra
        bits := t'14
        let some t'15 := t'13
          | return (none, bits, out)
        let some t'16 := (if 0 ≤ t'15 ∧ t'15 ≤ (2 ^ 64 - 1) then Except.ok t'15 else Except.error ()).toOption
          | return (none, bits, out)
        let length := base + t'16
        let (t'17, t'18) := Gen.projections.models.inflate.Bits.decode (α := α) bits dist
        bits := t'18
        let some t'19 := t'17
          | return (none, bits, out)
        let (t'20, t'21) := Gen.projections.models.inflate.Bits.decode (α := α) bits dist
        bits := t'21
        let some t'22 := t'20
          | return (none, bits, out)
        let dist_symbol := t'22
        let some t'23 := Rs.getO (Gen.projections.models.inflate.DIST_BASE (α := α) : (Array Int)) dist_symbol
          | return (none, bits, out)
        let base'24 := t'23
        let some t'25 := Rs.getO (Gen.projections.models.inflate.DIST_EXTRA (α := α) : (Array Int)) dist_symbol
          | return (none, bits, out)
        let extra'26 := t'25
        let (t'27, t'28) := Gen.projections.models.inflate.Bits.pull (α := α) bits extra'26
        bits := t'28
        let some t'29 := t'27
          | return (none, bits, out)
        let (t'30, t'31) := Gen.projections.models.inflate.Bits.pull (α := α) bits extra'26
        bits := t'31
        let some t'32 := t'30
          | return (none, bits, out)
        let some t'33 := (if 0 ≤ t'32 ∧ t'32 ≤ (2 ^ 64 - 1) then Except.ok t'32 else Except.error ()).toOption
          | return (none, bits, out)
        let distance := base'24 + t'33
        if (distance = (0 : Int)) ∨ (distance > (Int.ofNat out.size)) then
          return (none, bits, out)
        for _ in Rs.rangeI (0 : Int) length do
          let source := (Int.ofNat out.size) - distance
          let some t'34 := Rs.getO out source
            | return (none, bits, out)
          let byte := t'34
          out := out.push byte
          if (Int.ofNat out.size) > (Gen.projections.models.inflate.MAX_OUT (α := α) : Int) then
            return (none, bits, out)
    if (Int.ofNat out.size) > (Gen.projections.models.inflate.MAX_OUT (α := α) : Int) then
      return (none, bits, out)
  return default

def Gen.projections.models.inflate.inflate_blocks {α : Type} [Num α] (data : (Array Int)) : (Option (Array Int)) := do
  let mut bits := (Gen.projections.models.inflate.Bits.new (α := α)) data
  let mut out : (Array Int) := #[]
  let t'1 ← Gen.projections.models.inflate.fixed_pair (α := α)
  let (fixed_lit, fixed_dist) := t'1
  for _ in [0:Rs.loopFuel] do
    let (t'2, t'3) := Gen.projections.models.inflate.Bits.pull (α := α) bits (1 : Int)
    bits := t'3
    let some t'4 := t'2
      | none
    let last := t'4
    let (t'5, t'6) := Gen.projections.models.inflate.Bits.pull (α := α) bits (2 : Int)
    bits := t'6
    let some t'7 := t'5
      | none
    let kind := t'7
    match kind with
    | 0 =>
      let leftover := Int.tmod bits.bits (8 : Int)
      if leftover ≠ (0 : Int) then
        let (t'9, t'10) := Gen.projections.models.inflate.Bits.pull (α := α) bits leftover
        bits := t'10
        let some t'11 := t'9
          | none
      let (t'12, t'13) := Gen.projections.models.inflate.Bits.pull (α := α) bits (16 : Int)
      bits := t'13
      let some t'14 := t'12
        | none
      let len := t'14
      let (t'15, t'16) := Gen.projections.models.inflate.Bits.pull (α := α) bits (16 : Int)
      bits := t'16
      let some t'17 := t'15
        | none
      let nlen := t'17
      if (Rs.bitXor len (65535 : Int)) ≠ nlen then
        return (← none)
      let start := bits.pos
      let t'18 ← (if 0 ≤ len ∧ len ≤ (2 ^ 64 - 1) then Except.ok len else Except.error ()).toOption
      let count := t'18
      let t'19 ← Rs.checkedI 0 (2 ^ 64 - 1) (start + count)
      let end' := t'19
      let t'20 ← if start ≤ end' ∧ end' ≤ Int.ofNat data.size then some (Rs.slice data start end') else none
      out := out ++ t'20
      bits := ({ bits with pos := end' } : Gen.projections.models.inflate.Bits)
      bits := ({ bits with acc := (0 : Int) } : Gen.projections.models.inflate.Bits)
      bits := ({ bits with bits := (0 : Int) } : Gen.projections.models.inflate.Bits)
    | 1 =>
      let (t'22, t'23, t'24) := Gen.projections.models.inflate.inflate_codes (α := α) bits fixed_lit fixed_dist out
      bits := t'23
      out := t'24
      let some t'25 := t'22
        | none
    | 2 =>
      let (t'27, t'28) := Gen.projections.models.inflate.dynamic_pair (α := α) bits
      bits := t'28
      let some t'29 := t'27
        | none
      let (lit, dist) := t'29
      let (t'30, t'31, t'32) := Gen.projections.models.inflate.inflate_codes (α := α) bits lit dist out
      bits := t'31
      out := t'32
      let some t'33 := t'30
        | none
    | _ =>
      return (← none)
    if last = (1 : Int) then
      return (← some out)
  return default

def Gen.projections.models.inflate.zlib_decode {α : Type} [Num α] (data : (Array Int)) : (Option (Array Int)) := Id.run do
  if (Int.ofNat data.size) < (6 : Int) then
    return none
  let cmf := Rs.idx data (0 : Int)
  let flg := Rs.idx data (1 : Int)
  if (((Int.tmod ((cmf * (256 : Int)) + flg) (31 : Int)) ≠ (0 : Int)) ∨ ((Rs.bitAnd cmf (15 : Int)) ≠ (8 : Int))) ∨ ((Rs.bitAnd flg (32 : Int)) ≠ (0 : Int)) then
    return none
  return (Gen.projections.models.inflate.inflate_blocks (α := α)) (Rs.slice data (2 : Int) (Int.ofNat data.size))

end ProjModel
