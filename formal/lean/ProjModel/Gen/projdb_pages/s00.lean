-- Written by formal/extract from src/projdb_pages.rs. Do not edit.
import ProjModel.World

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.projdb_pages.MAGIC {α : Type} [Num α] : (Array Int) :=
  #[(80 : Int), (82 : Int), (74 : Int), (50 : Int)]

@[nospecialize] def Gen.projdb_pages.PAGE {α : Type} [Num α] : Int :=
  (4096 : Int)

@[nospecialize] def Gen.projdb_pages.HEADER {α : Type} [Num α] : Int :=
  (32 : Int)

@[nospecialize] def Gen.projdb_pages.long {α : Type} [Num α] (bytes : (Array Int)) (at' : Int) : (Option Int) := do
  let t'1 ← if at' ≤ (at' + (8 : Int)) ∧ (at' + (8 : Int)) ≤ Int.ofNat bytes.size then some (Rs.slice bytes at' (at' + (8 : Int))) else none
  let raw := t'1
  (if 0 ≤ (Rs.leInt raw) ∧ (Rs.leInt raw) ≤ (2 ^ 64 - 1) then Except.ok (Rs.leInt raw) else Except.error ()).toOption

@[nospecialize] def Gen.projdb_pages.read_u32 {α : Type} [Num α] (bytes : (Array Int)) (at' : Int) : (Option Int) := do
  let t'1 ← if at' ≤ (at' + (4 : Int)) ∧ (at' + (4 : Int)) ≤ Int.ofNat bytes.size then some (Rs.slice bytes at' (at' + (4 : Int))) else none
  let raw := t'1
  some (Rs.leInt raw)

@[nospecialize] def Gen.projdb_pages.number {α : Type} [Num α] (bytes : (Array Int)) (at' : Int) : (Option Int) := do
  let t'1 ← (Gen.projdb_pages.read_u32 (α := α)) bytes at'
  let value := t'1
  (if 0 ≤ value ∧ value ≤ (2 ^ 64 - 1) then Except.ok value else Except.error ()).toOption

@[nospecialize] def Gen.projdb_pages.mapping {α : Type} [Num α] (line : String) (start : Int) (end' : Int) : (Option (String × Int × Int)) := do
  let fields := Rs.splitn line (6 : Int) (Rs.pChar ' ')
  let t'1 ← Rs.getO fields 0
  let t'2 ← Rs.splitOnce t'1 (Rs.pChar '-')
  let (from', to) := t'2
  let t'3 ← (Rs.parseRadix 0 (2 ^ 64 - 1) from' (16 : Int)).toOption
  let from''4 := t'3
  let t'5 ← (Rs.parseRadix 0 (2 ^ 64 - 1) to (16 : Int)).toOption
  let to'6 := t'5
  if (from''4 > start) ∨ (end' > to'6) then
    return (← none)
  let t'7 ← Rs.getO fields (1 : Int)
  let u_perms := t'7
  let t'8 ← Rs.getO fields (2 : Int)
  let t'9 ← (Rs.parseRadix 0 (2 ^ 64 - 1) t'8 (16 : Int)).toOption
  let file_offset := t'9
  let t'10 ← Rs.getO fields (3 : Int)
  let u_dev := t'10
  let t'11 ← Rs.getO fields (4 : Int)
  let t'12 ← (Rs.parseInt 0 (2 ^ 64 - 1) t'11).toOption
  let inode := t'12
  let t'13 ← Rs.getO fields (5 : Int)
  let path := Rs.trimStart t'13
  some (path, file_offset + (start - from''4), inode)

@[nospecialize] def Gen.projdb_pages.unfilter {α : Type} [Num α] (index : Int) (page : (Array Int)) (out : (Array Int)) : ((Option Unit) × (Array Int)) := Id.run do
  let mut out := out
  let start := if index = (0 : Int) then (100 : Int) else (0 : Int)
  let mut t'1 : Int := default
  match Rs.idx page start with
  | 2 | 5 =>
    let t'4 := start
    t'1 := start + (12 : Int)
  | 10 | 13 =>
    let t'7 := start
    t'1 := start + (8 : Int)
  | _ =>
    let t'10 := start
    return (some (), out)
  let array := t'1
  let cells := Rs.leInt #[Rs.idx page (start + (3 : Int)), Rs.idx page (start + (4 : Int))].reverse
  let some t'11 := if array ≤ (array + ((2 : Int) * cells)) ∧ (array + ((2 : Int) * cells)) ≤ Int.ofNat page.size then some (Rs.slice page array (array + ((2 : Int) * cells))) else none
    | return (none, out)
  let sizes := t'11
  let (high, low) := (Rs.slice sizes 0 cells, Rs.slice sizes cells (Int.ofNat sizes.size))
  let some t'12 := (if 0 ≤ (Gen.projdb_pages.PAGE (α := α) : Int) ∧ (Gen.projdb_pages.PAGE (α := α) : Int) ≤ (2 ^ 16 - 1) then Except.ok (Gen.projdb_pages.PAGE (α := α) : Int) else Except.error ()).toOption
    | return (none, out)
  let mut pointer := t'12
  for cell in Rs.rangeI (0 : Int) (Rs.imin cells (Int.tdiv ((Int.ofNat out.size) - array) (2 : Int))) do
    pointer := Rs.wrapU 16 (pointer - (Rs.leInt #[Rs.idx high cell, Rs.idx low cell].reverse))
    out := Rs.setIdx out (array + ((2 : Int) * cell)) (Rs.wrapU 8 (Rs.shr pointer (8 : Int)))
    out := Rs.setIdx out ((array + ((2 : Int) * cell)) + (1 : Int)) (Rs.wrapU 8 (Rs.bitAnd pointer (255 : Int)))
  return (some (), out)

@[nospecialize] def Gen.projdb_pages.READY {α : Type} [Num α] : Int :=
  (8 : Int)

@[nospecialize] def Gen.projdb_pages.DICTIONARY {α : Type} [Num α] : Int :=
  (8192 : Int)

@[nospecialize] def Gen.projdb_pages.STREAM {α : Type} [Num α] : Int :=
  (5120 : Int)

end ProjModel
