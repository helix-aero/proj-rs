-- Written by formal/extract from src/dms.rs. Do not edit.
import ProjModel.World

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.dms.MAX_WORK {α : Type} [Num α] : Int :=
  (64 : Int)

@[nospecialize] def Gen.dms.SYMBOLS {α : Type} [Num α] : (Array Int) :=
  #[(78 : Int), (110 : Int), (69 : Int), (101 : Int), (83 : Int), (115 : Int), (87 : Int), (119 : Int)]

@[nospecialize] def Gen.dms.DEG_TO_RAD {α : Type} [Num α] : α :=
  (0.017453292519943296 : α)

@[nospecialize] def Gen.dms.VM {α : Type} [Num α] : (Array α) :=
  #[(Gen.dms.DEG_TO_RAD (α := α) : α), (0.0002908882086657216 : α), (0.00000484813681109536 : α)]

@[nospecialize] def Gen.dms.strtod {α : Type} [Num α] (text : (Array Int)) : (α × Int) := Id.run do
  let mut i := (0 : Int)
  for _ in [0:Rs.loopFuel] do
    if ¬ (((Option.map (fun (x__ : Int) => Rs.isAsciiWs x__) (Rs.getO text i)).getD false) = true) then break
    i := i + (1 : Int)
  let number_start := i
  if (match Rs.getO text i with | some 43 | some 45 => true | _ => false) = true then
    i := i + (1 : Int)
  let digits_start := i
  for _ in [0:Rs.loopFuel] do
    if ¬ (((Option.map (fun (x__ : Int) => Rs.isDigit x__) (Rs.getO text i)).getD false) = true) then break
    i := i + (1 : Int)
  let mut digits := i - digits_start
  if (Rs.getO text i) = (some (46 : Int)) then
    i := i + (1 : Int)
    let fraction := i
    for _ in [0:Rs.loopFuel] do
      if ¬ (((Option.map (fun (x__ : Int) => Rs.isDigit x__) (Rs.getO text i)).getD false) = true) then break
      i := i + (1 : Int)
    digits := digits + (i - fraction)
  if digits = (0 : Int) then
    return ((0.0 : α), (0 : Int))
  if (match Rs.getO text i with | some 101 | some 69 => true | _ => false) = true then
    let mut j := i + (1 : Int)
    if (match Rs.getO text j with | some 43 | some 45 => true | _ => false) = true then
      j := j + (1 : Int)
    let exponent := j
    for _ in [0:Rs.loopFuel] do
      if ¬ (((Option.map (fun (x__ : Int) => Rs.isDigit x__) (Rs.getO text j)).getD false) = true) then break
      j := j + (1 : Int)
    if j > exponent then
      i := j
  let value := ((Rs.fromUtf8 (Rs.slice text number_start i)).toOption.bind (fun (s : String) => (Rs.parseF s : Except Unit α).toOption)).getD (0.0 : α)
  return (value, i)

@[nospecialize] def Gen.dms.strtod_before_d {α : Type} [Num α] (text : (Array Int)) : (α × Int) :=
  (let cut := ((text.findIdx? (fun (c : Int) => (decide (c = (100 : Int))) || (decide (c = (68 : Int))))).map Int.ofNat).getD (Int.ofNat text.size); (Gen.dms.strtod (α := α)) (Rs.slice text (0 : Int) cut))

@[nospecialize] def Gen.dms.dmstor_with_end {α : Type} [Num α] (text : (Array Int)) : (α × Int) := Id.run do
  let bytes := text
  let mut start := (0 : Int)
  for _ in [0:Rs.loopFuel] do
    if ¬ (((Option.map (fun (x__ : Int) => Rs.isAsciiWs x__) (Rs.getO bytes start)).getD false) = true) then break
    start := start + (1 : Int)
  let mut work : (Array Int) := #[]
  let mut index := start
  for _ in [0:Rs.loopFuel] do
    if ¬ (((Int.ofNat work.size) < ((Gen.dms.MAX_WORK (α := α) : Int) - (1 : Int))) ∧ (((Option.map (fun (c : Int) => ((Rs.isGraphic c) || (decide (c = (194 : Int)))) || (decide (c = (176 : Int)))) (Rs.getO bytes index)).getD false) = true)) then break
    work := work.push (Rs.idx bytes index)
    index := index + (1 : Int)
  let mut pos := (0 : Int)
  let mut sign := (43 : Int)
  match Rs.getO work 0 with
  | some c =>
    if (c = (43 : Int)) ∨ (c = (45 : Int)) then
      sign := c
      pos := (1 : Int)
  | _ =>
    pure ()
  let mut value := (0.0 : α)
  let mut nl := (0 : Int)
  for _ in [0:Rs.loopFuel] do
    if ¬ (nl < (3 : Int)) then break
    if ¬ (((Option.map (fun (c : Int) => (Rs.isDigit c) || (decide (c = (46 : Int)))) (Rs.getO work pos)).getD false) = true) then
      break
    let (tv, used) := (Gen.dms.strtod_before_d (α := α)) (Rs.slice work pos (Int.ofNat work.size))
    pos := pos + used
    let mut advance := (1 : Int)
    let next := Rs.getO work pos
    let mut t'3 : Int := default
    let t'4 := next
    match t'4 with
    | some 68 | some 100 | some 176 =>
      t'3 := (0 : Int)
    | some 39 =>
      t'3 := (1 : Int)
    | some 34 =>
      t'3 := (2 : Int)
    | some 194 =>
      if ((Rs.getO work (pos + (1 : Int))) = (some (176 : Int))) then
        advance := (2 : Int)
        t'3 := (0 : Int)
      else
        match t'4 with
        | some 114 | some 82 =>
          if nl ≠ (0 : Int) then
            return ((Num.infinity : α), start + pos)
          value := tv
          pos := pos + (1 : Int)
          break
        | _ =>
          value := value + (tv * (Rs.idx (Gen.dms.VM (α := α) : (Array α)) nl))
          break
    | _ =>
      match t'4 with
      | some 114 | some 82 =>
        if nl ≠ (0 : Int) then
          return ((Num.infinity : α), start + pos)
        value := tv
        pos := pos + (1 : Int)
        break
      | _ =>
        value := value + (tv * (Rs.idx (Gen.dms.VM (α := α) : (Array α)) nl))
        break
    let group := t'3
    if group < nl then
      return ((Num.infinity : α), start + pos)
    value := value + (tv * (Rs.idx (Gen.dms.VM (α := α) : (Array α)) group))
    pos := pos + advance
    nl := group + (1 : Int)
  match (Rs.getO work pos).bind (fun (c : Int) => ((Gen.dms.SYMBOLS (α := α) : (Array Int)).findIdx? (fun (s : Int) => decide (s = c))).map Int.ofNat) with
  | some index'13 =>
    sign := if index'13 ≥ (4 : Int) then (45 : Int) else (43 : Int)
    pos := pos + (1 : Int)
  | _ =>
    pure ()
  if sign = (45 : Int) then
    value := -value
  return (value, start + pos)

@[nospecialize] def Gen.dms.dmstor {α : Type} [Num α] (text : (Array Int)) : α :=
  ((Gen.dms.dmstor_with_end (α := α)) text).1

inductive Gen.dms.DmsWidth where
  | Trimmed
  | Fixed
deriving Inhabited, Repr, DecidableEq
def Gen.dms.DmsWidth.toIdx : Gen.dms.DmsWidth → Int
  | .Trimmed => 0
  | .Fixed => 1

structure Gen.dms.DmsFormat where
  decimals : Int
  width : Gen.dms.DmsWidth
deriving Inhabited, Repr, DecidableEq

@[nospecialize] def Gen.dms.DmsFormat.new {α : Type} [Num α] (decimals : Int) (width : Gen.dms.DmsWidth) : (Option Gen.dms.DmsFormat) :=
  if (decide (decimals < (9 : Int))) then some ({ decimals := decimals, width := width } : Gen.dms.DmsFormat) else none

@[nospecialize] def Gen.dms.DmsFormat.set {α : Type} [Num α] (self : Gen.dms.DmsFormat) (decimals : Int) (width : Gen.dms.DmsWidth) : Gen.dms.DmsFormat := Id.run do
  let mut self := self
  match (Gen.dms.DmsFormat.new (α := α)) decimals width with
  | some format =>
    self := format
  | _ =>
    pure ()
  return self

inductive Gen.dms.DmsSign where
  | Hemisphere (positive : Char) (negative : Char)
  | Minus
deriving Inhabited, Repr, DecidableEq

@[nospecialize] def Gen.dms.c_fixed {α : Type} [Num α] (value : α) (decimals : Int) : String :=
  if (Num.isNan value) = true then (let text := if (Num.isSignNegative value) = true then "-nan" else "nan"; text) else (Num.fixed (Int.toNat decimals) value)

@[nospecialize] def Gen.dms.c_int {α : Type} [Num α] (value : α) : Int :=
  (let whole := Num.trunc value; if (decide ((-2147483648.0 : α) ≤ whole) && decide (whole ≤ (2147483647.0 : α))) = true then (Rs.satInt (-(2 ^ 31)) (2 ^ 31 - 1) whole) else ((-(2 ^ 31)) : Int))

@[nospecialize] def Gen.dms.cut {α : Type} [Num α] (text : String) (room : Int) : (Array Int) := Id.run do
  let mut bytes := Rs.bytes text
  bytes := Rs.slice bytes 0 room
  return bytes

@[nospecialize] def Gen.dms.trim_seconds {α : Type} [Num α] (bytes : (Array Int)) (suffix_len : Int) : (Array Int) := Id.run do
  let mut bytes := bytes
  let len := Int.ofNat bytes.size
  if suffix_len > len then
    return bytes
  let mut q := len - suffix_len
  let mut p := q
  for _ in [0:Rs.loopFuel] do
    if ¬ ((p > (0 : Int)) ∧ ((Rs.idx bytes p) = (48 : Int))) then break
    p := p - (1 : Int)
  if (Rs.idx bytes p) ≠ (46 : Int) then
    p := p + (1 : Int)
  q := q + (1 : Int)
  if q ≠ p then
    let tail := Rs.slice bytes q (Int.ofNat bytes.size)
    bytes := Rs.slice bytes 0 p
    bytes := bytes ++ tail
  return bytes

@[nospecialize] def Gen.dms.degrees_text {α : Type} [Num α] (value : α) (letter : (Option Char)) (format : Gen.dms.DmsFormat) (room : Int) : (Array Int) := Id.run do
  let fract := format.decimals
  let mut res := (1.0 : α)
  for _ in Rs.rangeI (0 : Int) fract do
    res := res * (10.0 : α)
  let res60 := res * (60.0 : α)
  let conv := if fract = (3 : Int) then (206264806.24709636 : α) else ((((180.0 : α) * (3600.0 : α)) * res) / (Num.pi : α))
  let r := Num.floor ((value * conv) + (0.5 : α))
  let sec := Num.rem (r / res) (60.0 : α)
  let r'1 := Num.floor (r / res60)
  let min' := (Gen.dms.c_int (α := α)) (Num.rem r'1 (60.0 : α))
  let deg := (Gen.dms.c_int (α := α)) (Num.floor (r'1 / (60.0 : α)))
  let suffix := match letter with | some letter'2 => String.singleton letter'2 | none => ""
  if format.width = Gen.dms.DmsWidth.Fixed then
    let width := (fract + (2 : Int)) + (if (decide (fract > (0 : Int))) then (1 : Int) else 0)
    let seconds := if (Num.isFinite sec) = true then (Rs.padLeft (Int.toNat width) '0' (Num.fixed (Int.toNat fract) sec)) else (Rs.padLeft (Int.toNat width) ' ' ((Gen.dms.c_fixed (α := α)) sec fract))
    let text := (toString deg) ++ "d" ++ (Rs.padLeft 2 '0' (toString min')) ++ "'" ++ seconds ++ "\"" ++ suffix
    return (Gen.dms.cut (α := α)) text room
  else
    if ¬ Num.eq sec (0.0 : α) then
      let text := (toString deg) ++ "d" ++ (toString min') ++ "'" ++ ((Gen.dms.c_fixed (α := α)) sec fract) ++ "\"" ++ suffix
      let mut bytes := (Gen.dms.cut (α := α)) text room
      let suffix_len := if letter.isSome = true then (3 : Int) else (2 : Int)
      let t'4 := Gen.dms.trim_seconds (α := α) bytes suffix_len
      bytes := t'4
      return bytes
    else
      if min' ≠ (0 : Int) then
        return (Gen.dms.cut (α := α)) ((toString deg) ++ "d" ++ (toString min') ++ "'" ++ suffix) room
      else
        return (Gen.dms.cut (α := α)) ((toString deg) ++ "d" ++ suffix) room

@[nospecialize] def Gen.dms.letter_of {α : Type} [Num α] (letter : Char) : (Option Char) :=
  if (decide (letter ≠ '\x00')) then some letter else none

@[nospecialize] def Gen.dms.rtodms {α : Type} [Num α] (angle : α) (sign : Gen.dms.DmsSign) (format : Gen.dms.DmsFormat) (max_len : Int) : String := Id.run do
  if max_len = (0 : Int) then
    return ""
  let mut prefix' : String := ""
  let mut room := max_len
  let mut value := angle
  let mut t'1 : (Option Char) := default
  match sign with
  | Gen.dms.DmsSign.Hemisphere positive negative =>
    if angle < (0.0 : α) then
      value := -value
      t'1 := (Gen.dms.letter_of (α := α)) negative
    else
      t'1 := (Gen.dms.letter_of (α := α)) positive
  | Gen.dms.DmsSign.Minus =>
    if angle < (0.0 : α) then
      value := -value
      prefix' := prefix'.push '-'
      room := room - (1 : Int)
    t'1 := none
  let letter := t'1
  let body := (Gen.dms.degrees_text (α := α)) value letter format room
  prefix' := prefix' ++ (Rs.fromUtf8Lossy body)
  return prefix'

@[nospecialize] def Gen.dms.DmsFormat.default' {α : Type} [Num α] : Gen.dms.DmsFormat :=
  ({ decimals := (3 : Int), width := Gen.dms.DmsWidth.Trimmed } : Gen.dms.DmsFormat)

@[nospecialize] def Gen.dms.DmsFormat.decimals' {α : Type} [Num α] (self : Gen.dms.DmsFormat) : Int :=
  self.decimals

@[nospecialize] def Gen.dms.DmsFormat.width' {α : Type} [Num α] (self : Gen.dms.DmsFormat) : Gen.dms.DmsWidth :=
  self.width

end ProjModel
