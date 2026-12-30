-- Written by formal/extract from src/projections/models/inflate.rs. Do not edit.
import ProjModel.World

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.projections.models.inflate.adler32 {α : Type} [Num α] (data : (Array Int)) : Int := Id.run do
  let mut low := (1 : Int)
  let mut high := (0 : Int)
  for byte in data do
    low := Int.tmod (low + byte) (65521 : Int)
    high := Int.tmod (high + low) (65521 : Int)
  return (high * (65536 : Int)) + low

structure Gen.projections.models.inflate.Bits where
  data : (Array Int)
  pos : Int
  acc : Int
  bits : Int
deriving Inhabited, Repr, DecidableEq

@[nospecialize] def Gen.projections.models.inflate.Bits.new {α : Type} [Num α] (data : (Array Int)) : Gen.projections.models.inflate.Bits :=
  ({ data := data, pos := (0 : Int), acc := (0 : Int), bits := (0 : Int) } : Gen.projections.models.inflate.Bits)

@[nospecialize] def Gen.projections.models.inflate.Bits.pull {α : Type} [Num α] (self : Gen.projections.models.inflate.Bits) (n : Int) : ((Option Int) × Gen.projections.models.inflate.Bits) := Id.run do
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

@[nospecialize] def Gen.projections.models.inflate.MAX_BITS {α : Type} [Num α] : Int :=
  (15 : Int)

@[nospecialize] def Gen.projections.models.inflate.Bits.decode {α : Type} [Num α] (self : Gen.projections.models.inflate.Bits) (huff : Gen.projections.models.inflate.Huff) : ((Option Int) × Gen.projections.models.inflate.Bits) := Id.run do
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

@[nospecialize] def Gen.projections.models.inflate.ORDER {α : Type} [Num α] : (Array Int) :=
  #[(16 : Int), (17 : Int), (18 : Int), (0 : Int), (8 : Int), (7 : Int),
    (9 : Int), (6 : Int), (10 : Int), (5 : Int), (11 : Int), (4 : Int),
    (12 : Int), (3 : Int), (13 : Int), (2 : Int), (14 : Int), (1 : Int),
    (15 : Int)]

@[nospecialize] def Gen.projections.models.inflate.construct {α : Type} [Num α] (lengths : (Array Int)) : (Option Gen.projections.models.inflate.Huff) := do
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
      let t'6 := slot
      symbol := Rs.setIdx symbol t'6 t'4
  some ({ count := count, symbol := symbol } : Gen.projections.models.inflate.Huff)

@[nospecialize] def Gen.projections.models.inflate.dynamic_pair {α : Type} [Num α] (bits : Gen.projections.models.inflate.Bits) : ((Option (Gen.projections.models.inflate.Huff × Gen.projections.models.inflate.Huff)) × Gen.projections.models.inflate.Bits) := Id.run do
  let mut bits := bits
  let (t'1, t'2) := Gen.projections.models.inflate.Bits.pull (α := α) bits (5 : Int)
  bits := t'2
  let some t'3 := t'1
    | return (none, bits)
  let some t'4 := (if 0 ≤ (t'3 + (257 : Int)) ∧ (t'3 + (257 : Int)) ≤ (2 ^ 64 - 1) then Except.ok (t'3 + (257 : Int)) else Except.error ()).toOption
    | return (none, bits)
  let n_lit := t'4
  let (t'5, t'6) := Gen.projections.models.inflate.Bits.pull (α := α) bits (5 : Int)
  bits := t'6
  let some t'7 := t'5
    | return (none, bits)
  let some t'8 := (if 0 ≤ (t'7 + (1 : Int)) ∧ (t'7 + (1 : Int)) ≤ (2 ^ 64 - 1) then Except.ok (t'7 + (1 : Int)) else Except.error ()).toOption
    | return (none, bits)
  let n_dist := t'8
  let (t'9, t'10) := Gen.projections.models.inflate.Bits.pull (α := α) bits (4 : Int)
  bits := t'10
  let some t'11 := t'9
    | return (none, bits)
  let some t'12 := (if 0 ≤ (t'11 + (4 : Int)) ∧ (t'11 + (4 : Int)) ≤ (2 ^ 64 - 1) then Except.ok (t'11 + (4 : Int)) else Except.error ()).toOption
    | return (none, bits)
  let n_code := t'12
  if ((n_lit > (286 : Int)) ∨ (n_dist > (30 : Int))) ∨ (n_code > (19 : Int)) then
    return (none, bits)
  let mut code_len := Array.replicate (Int.toNat (19 : Int)) (0 : Int)
  for index in Rs.rangeI (0 : Int) n_code do
    let (t'13, t'14) := Gen.projections.models.inflate.Bits.pull (α := α) bits (3 : Int)
    bits := t'14
    let some t'15 := t'13
      | return (none, bits)
    let some t'16 := (if 0 ≤ t'15 ∧ t'15 ≤ (2 ^ 16 - 1) then Except.ok t'15 else Except.error ()).toOption
      | return (none, bits)
    code_len := Rs.setIdx code_len (Rs.idx (Gen.projections.models.inflate.ORDER (α := α) : (Array Int)) index) t'16
  let some t'17 := (Gen.projections.models.inflate.construct (α := α)) code_len
    | return (none, bits)
  let coder := t'17
  let mut lengths := Array.replicate (Int.toNat (n_lit + n_dist)) (0 : Int)
  let mut index := (0 : Int)
  for _ in [0:Rs.loopFuel] do
    if ¬ (index < (Int.ofNat lengths.size)) then break
    let (t'18, t'19) := Gen.projections.models.inflate.Bits.decode (α := α) bits coder
    bits := t'19
    let some t'20 := t'18
      | return (none, bits)
    let symbol := t'20
    let t'21 := symbol
    let part__22 := t'21
    if ((0 : Int) ≤ part__22 ∧ part__22 ≤ (15 : Int)) then
      lengths := Rs.setIdx lengths index symbol
      index := index + (1 : Int)
    else
      match t'21 with
      | 16 =>
        if index = (0 : Int) then
          return (none, bits)
        let (t'24, t'25) := Gen.projections.models.inflate.Bits.pull (α := α) bits (2 : Int)
        bits := t'25
        let some t'26 := t'24
          | return (none, bits)
        let some t'27 := (if 0 ≤ (t'26 + (3 : Int)) ∧ (t'26 + (3 : Int)) ≤ (2 ^ 64 - 1) then Except.ok (t'26 + (3 : Int)) else Except.error ()).toOption
          | return (none, bits)
        let run := t'27
        let previous := Rs.idx lengths (index - (1 : Int))
        for _ in Rs.rangeI (0 : Int) run do
          let some t'28 := Rs.getO lengths index
            | return (none, bits)
          let t'29 := previous
          let t'31 := index
          lengths := Rs.setIdx lengths t'31 t'29
          index := index + (1 : Int)
      | 17 =>
        let (t'33, t'34) := Gen.projections.models.inflate.Bits.pull (α := α) bits (3 : Int)
        bits := t'34
        let some t'35 := t'33
          | return (none, bits)
        let some t'36 := (if 0 ≤ (t'35 + (3 : Int)) ∧ (t'35 + (3 : Int)) ≤ (2 ^ 64 - 1) then Except.ok (t'35 + (3 : Int)) else Except.error ()).toOption
          | return (none, bits)
        let run := t'36
        let some t'37 := Rs.checkedI 0 (2 ^ 64 - 1) (index + run)
          | return (none, bits)
        index := t'37
      | 18 =>
        let (t'39, t'40) := Gen.projections.models.inflate.Bits.pull (α := α) bits (7 : Int)
        bits := t'40
        let some t'41 := t'39
          | return (none, bits)
        let some t'42 := (if 0 ≤ (t'41 + (11 : Int)) ∧ (t'41 + (11 : Int)) ≤ (2 ^ 64 - 1) then Except.ok (t'41 + (11 : Int)) else Except.error ()).toOption
          | return (none, bits)
        let run := t'42
        let some t'43 := Rs.checkedI 0 (2 ^ 64 - 1) (index + run)
          | return (none, bits)
        index := t'43
      | _ =>
        return (none, bits)
  if index ≠ (Int.ofNat lengths.size) then
    return (none, bits)
  let some t'45 := (Gen.projections.models.inflate.construct (α := α)) (Rs.slice lengths (0 : Int) n_lit)
    | return (none, bits)
  let some t'46 := (Gen.projections.models.inflate.construct (α := α)) (Rs.slice lengths n_lit (Int.ofNat lengths.size))
    | return (none, bits)
  return (some (t'45, t'46), bits)

@[nospecialize] def Gen.projections.models.inflate.fixed_pair {α : Type} [Num α] : (Option (Gen.projections.models.inflate.Huff × Gen.projections.models.inflate.Huff)) := do
  let mut lit := Array.replicate (Int.toNat (288 : Int)) (0 : Int)
  for t'2 in Rs.rangeI 0 (Int.ofNat lit.size) do
    let index := t'2
    let t'5 := t'2
    lit := Rs.setIdx lit t'5 (let t'6 := index; (let part__7 := t'6; if ((0 : Int) ≤ part__7 ∧ part__7 ≤ (143 : Int)) then (8 : Int) else (let part__8 := t'6; if ((144 : Int) ≤ part__8 ∧ part__8 ≤ (255 : Int)) then (9 : Int) else (let part__9 := t'6; if ((256 : Int) ≤ part__9 ∧ part__9 ≤ (279 : Int)) then (7 : Int) else (match t'6 with | _ => (8 : Int))))))
  let dist := Array.replicate (Int.toNat (30 : Int)) (5 : Int)
  let t'10 ← (Gen.projections.models.inflate.construct (α := α)) lit
  let t'11 ← (Gen.projections.models.inflate.construct (α := α)) dist
  some (t'10, t'11)

@[nospecialize] def Gen.projections.models.inflate.DIST_BASE {α : Type} [Num α] : (Array Int) :=
  #[(1 : Int), (2 : Int), (3 : Int), (4 : Int), (5 : Int), (7 : Int),
    (9 : Int), (13 : Int), (17 : Int), (25 : Int), (33 : Int), (49 : Int),
    (65 : Int), (97 : Int), (129 : Int), (193 : Int), (257 : Int), (385 : Int),
    (513 : Int), (769 : Int), (1025 : Int), (1537 : Int), (2049 : Int), (3073 : Int),
    (4097 : Int), (6145 : Int), (8193 : Int), (12289 : Int), (16385 : Int), (24577 : Int)]

@[nospecialize] def Gen.projections.models.inflate.DIST_EXTRA {α : Type} [Num α] : (Array Int) :=
  #[(0 : Int), (0 : Int), (0 : Int), (0 : Int), (1 : Int), (1 : Int),
    (2 : Int), (2 : Int), (3 : Int), (3 : Int), (4 : Int), (4 : Int),
    (5 : Int), (5 : Int), (6 : Int), (6 : Int), (7 : Int), (7 : Int),
    (8 : Int), (8 : Int), (9 : Int), (9 : Int), (10 : Int), (10 : Int),
    (11 : Int), (11 : Int), (12 : Int), (12 : Int), (13 : Int), (13 : Int)]

@[nospecialize] def Gen.projections.models.inflate.LEN_BASE {α : Type} [Num α] : (Array Int) :=
  #[(3 : Int), (4 : Int), (5 : Int), (6 : Int), (7 : Int), (8 : Int),
    (9 : Int), (10 : Int), (11 : Int), (13 : Int), (15 : Int), (17 : Int),
    (19 : Int), (23 : Int), (27 : Int), (31 : Int), (35 : Int), (43 : Int),
    (51 : Int), (59 : Int), (67 : Int), (83 : Int), (99 : Int), (115 : Int),
    (131 : Int), (163 : Int), (195 : Int), (227 : Int), (258 : Int)]

@[nospecialize] def Gen.projections.models.inflate.LEN_EXTRA {α : Type} [Num α] : (Array Int) :=
  #[(0 : Int), (0 : Int), (0 : Int), (0 : Int), (0 : Int), (0 : Int),
    (0 : Int), (0 : Int), (1 : Int), (1 : Int), (1 : Int), (1 : Int),
    (2 : Int), (2 : Int), (2 : Int), (2 : Int), (3 : Int), (3 : Int),
    (3 : Int), (3 : Int), (4 : Int), (4 : Int), (4 : Int), (4 : Int),
    (5 : Int), (5 : Int), (5 : Int), (5 : Int), (0 : Int)]

@[nospecialize] def Gen.projections.models.inflate.MAX_OUT {α : Type} [Num α] : Int :=
  ((32 : Int) * (1024 : Int)) * (1024 : Int)

@[nospecialize] def Gen.projections.models.inflate.inflate_codes {α : Type} [Num α] (bits : Gen.projections.models.inflate.Bits) (lit : Gen.projections.models.inflate.Huff) (dist : Gen.projections.models.inflate.Huff) (out : (Array Int)) : ((Option Unit) × Gen.projections.models.inflate.Bits × (Array Int)) := Id.run do
  let mut bits := bits
  let mut out := out
  for _ in [0:Rs.loopFuel] do
    let (t'1, t'2) := Gen.projections.models.inflate.Bits.decode (α := α) bits lit
    bits := t'2
    let some t'3 := t'1
      | return (none, bits, out)
    let symbol := t'3
    if symbol < (256 : Int) then
      let some t'4 := (if 0 ≤ symbol ∧ symbol ≤ (2 ^ 8 - 1) then Except.ok symbol else Except.error ()).toOption
        | return (none, bits, out)
      out := out.push t'4
    else
      if symbol = (256 : Int) then
        return (some (), bits, out)
      else
        let length_index := symbol - (257 : Int)
        let some t'5 := Rs.getO (Gen.projections.models.inflate.LEN_BASE (α := α) : (Array Int)) length_index
          | return (none, bits, out)
        let base := t'5
        let some t'6 := Rs.getO (Gen.projections.models.inflate.LEN_EXTRA (α := α) : (Array Int)) length_index
          | return (none, bits, out)
        let extra := t'6
        let (t'7, t'8) := Gen.projections.models.inflate.Bits.pull (α := α) bits extra
        bits := t'8
        let some t'9 := t'7
          | return (none, bits, out)
        let some t'10 := (if 0 ≤ t'9 ∧ t'9 ≤ (2 ^ 64 - 1) then Except.ok t'9 else Except.error ()).toOption
          | return (none, bits, out)
        let length := base + t'10
        let (t'11, t'12) := Gen.projections.models.inflate.Bits.decode (α := α) bits dist
        bits := t'12
        let some t'13 := t'11
          | return (none, bits, out)
        let dist_symbol := t'13
        let some t'14 := Rs.getO (Gen.projections.models.inflate.DIST_BASE (α := α) : (Array Int)) dist_symbol
          | return (none, bits, out)
        let base'15 := t'14
        let some t'16 := Rs.getO (Gen.projections.models.inflate.DIST_EXTRA (α := α) : (Array Int)) dist_symbol
          | return (none, bits, out)
        let extra'17 := t'16
        let (t'18, t'19) := Gen.projections.models.inflate.Bits.pull (α := α) bits extra'17
        bits := t'19
        let some t'20 := t'18
          | return (none, bits, out)
        let some t'21 := (if 0 ≤ t'20 ∧ t'20 ≤ (2 ^ 64 - 1) then Except.ok t'20 else Except.error ()).toOption
          | return (none, bits, out)
        let distance := base'15 + t'21
        if (distance = (0 : Int)) ∨ (distance > (Int.ofNat out.size)) then
          return (none, bits, out)
        for _ in Rs.rangeI (0 : Int) length do
          let source := (Int.ofNat out.size) - distance
          let some t'22 := Rs.getO out source
            | return (none, bits, out)
          let byte := t'22
          out := out.push byte
          if (Int.ofNat out.size) > (Gen.projections.models.inflate.MAX_OUT (α := α) : Int) then
            return (none, bits, out)
    if (Int.ofNat out.size) > (Gen.projections.models.inflate.MAX_OUT (α := α) : Int) then
      return (none, bits, out)
  return default

@[nospecialize] def Gen.projections.models.inflate.inflate_blocks {α : Type} [Num α] (data : (Array Int)) : (Option ((Array Int) × Int)) := do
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
      return (← some (out, bits.pos))
  return default

@[nospecialize] def Gen.projections.models.inflate.zlib_decode {α : Type} [Num α] (data : (Array Int)) : (Option (Array Int)) := do
  if (Int.ofNat data.size) < (6 : Int) then
    return (← none)
  let cmf := Rs.idx data (0 : Int)
  let flg := Rs.idx data (1 : Int)
  if (((Int.tmod ((cmf * (256 : Int)) + flg) (31 : Int)) ≠ (0 : Int)) ∨ ((Rs.bitAnd cmf (15 : Int)) ≠ (8 : Int))) ∨ ((Rs.bitAnd flg (32 : Int)) ≠ (0 : Int)) then
    return (← none)
  let t'1 ← (Gen.projections.models.inflate.inflate_blocks (α := α)) (Rs.slice data (2 : Int) (Int.ofNat data.size))
  let (out, used) := t'1
  let t'2 ← Rs.checkedI 0 (2 ^ 64 - 1) (used + (2 : Int))
  let start := t'2
  let t'3 ← Rs.checkedI 0 (2 ^ 64 - 1) (start + (4 : Int))
  let t'4 ← if start ≤ t'3 ∧ t'3 ≤ Int.ofNat data.size then some (Rs.slice data start t'3) else none
  let stored := t'4
  let sum := Rs.leInt #[Rs.idx stored (0 : Int), Rs.idx stored (1 : Int), Rs.idx stored (2 : Int), Rs.idx stored (3 : Int)].reverse
  if (decide (sum = ((Gen.projections.models.inflate.adler32 (α := α)) out))) then some out else none

end ProjModel
