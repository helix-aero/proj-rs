-- Written by formal/extract from src/projections/models/grid_tiff.rs. Do not edit.
import ProjModel.World

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

structure Gen.projections.models.grid_tiff.Entry where
  tag : Int
  kind : Int
  n : Int
  raw : Int
deriving Inhabited, Repr, DecidableEq

structure Gen.projections.models.grid_tiff.Placed (α : Type) where
  west : α
  south : α
  east : α
  north : α
  res_x : α
  res_y : α
  geographic : Bool
  bottom_up : Bool
deriving Inhabited

@[nospecialize] def Gen.projections.models.grid_tiff.find {α : Type} [Num α] (entries : (Array Gen.projections.models.grid_tiff.Entry)) (tag : Int) : (Option Gen.projections.models.grid_tiff.Entry) :=
  entries.find? (fun (entry : Gen.projections.models.grid_tiff.Entry) => decide (entry.tag = tag))

@[nospecialize] def Gen.projections.models.grid_tiff.u16_at {α : Type} [Num α] (bytes : (Array Int)) (offset : Int) : (Option Int) := do
  let t'1 ← if offset ≤ (offset + (2 : Int)) ∧ (offset + (2 : Int)) ≤ Int.ofNat bytes.size then some (Rs.slice bytes offset (offset + (2 : Int))) else none
  let chunk := t'1
  some (Rs.leInt #[Rs.idx chunk (0 : Int), Rs.idx chunk (1 : Int)])

@[nospecialize] def Gen.projections.models.grid_tiff.entry_shorts {α : Type} [Num α] (entries : (Array Gen.projections.models.grid_tiff.Entry)) (bytes : (Array Int)) (tag : Int) : (Option (Array Int)) := do
  let t'1 ← (Gen.projections.models.grid_tiff.find (α := α)) entries tag
  let entry := t'1
  if entry.kind ≠ (3 : Int) then
    return (← none)
  let t'2 ← (if 0 ≤ entry.n ∧ entry.n ≤ (2 ^ 64 - 1) then Except.ok entry.n else Except.error ()).toOption
  let n := t'2
  if n = (0 : Int) then
    return (← none)
  if n = (1 : Int) then
    let t'3 ← (if 0 ≤ (Rs.bitAnd entry.raw (65535 : Int)) ∧ (Rs.bitAnd entry.raw (65535 : Int)) ≤ (2 ^ 16 - 1) then Except.ok (Rs.bitAnd entry.raw (65535 : Int)) else Except.error ()).toOption
    return (← some #[t'3])
  if (n = (2 : Int)) ∧ (entry.kind = (3 : Int)) then
    let t'4 ← (if 0 ≤ (Rs.bitAnd entry.raw (65535 : Int)) ∧ (Rs.bitAnd entry.raw (65535 : Int)) ≤ (2 ^ 16 - 1) then Except.ok (Rs.bitAnd entry.raw (65535 : Int)) else Except.error ()).toOption
    let lo := t'4
    let t'5 ← (if 0 ≤ (Rs.shr entry.raw (16 : Int)) ∧ (Rs.shr entry.raw (16 : Int)) ≤ (2 ^ 16 - 1) then Except.ok (Rs.shr entry.raw (16 : Int)) else Except.error ()).toOption
    let hi := t'5
    return (← some #[lo, hi])
  let t'6 ← (if 0 ≤ entry.raw ∧ entry.raw ≤ (2 ^ 64 - 1) then Except.ok entry.raw else Except.error ()).toOption
  let start := t'6
  let mut out : (Array Int) := #[]
  for index in Rs.rangeI (0 : Int) n do
    let t'7 ← (Gen.projections.models.grid_tiff.u16_at (α := α)) bytes (start + (index * (2 : Int)))
    out := out.push t'7
  some out

@[nospecialize] def Gen.projections.models.grid_tiff.entry_u16 {α : Type} [Num α] (entries : (Array Gen.projections.models.grid_tiff.Entry)) (tag : Int) : (Option Int) := do
  let t'1 ← (Gen.projections.models.grid_tiff.find (α := α)) entries tag
  let entry := t'1
  if (entry.kind = (3 : Int)) ∧ (entry.n = (1 : Int)) then
    (if 0 ≤ (Rs.bitAnd entry.raw (65535 : Int)) ∧ (Rs.bitAnd entry.raw (65535 : Int)) ≤ (2 ^ 16 - 1) then Except.ok (Rs.bitAnd entry.raw (65535 : Int)) else Except.error ()).toOption
  else
    if (entry.kind = (4 : Int)) ∧ (entry.n = (1 : Int)) then
      (if 0 ≤ entry.raw ∧ entry.raw ≤ (2 ^ 16 - 1) then Except.ok entry.raw else Except.error ()).toOption
    else
      none

@[nospecialize] def Gen.projections.models.grid_tiff.u32_at {α : Type} [Num α] (bytes : (Array Int)) (offset : Int) : (Option Int) := do
  let t'1 ← if offset ≤ (offset + (4 : Int)) ∧ (offset + (4 : Int)) ≤ Int.ofNat bytes.size then some (Rs.slice bytes offset (offset + (4 : Int))) else none
  let chunk := t'1
  some (Rs.leInt #[Rs.idx chunk (0 : Int), Rs.idx chunk (1 : Int), Rs.idx chunk (2 : Int), Rs.idx chunk (3 : Int)])

@[nospecialize] def Gen.projections.models.grid_tiff.entry_u32s {α : Type} [Num α] (entries : (Array Gen.projections.models.grid_tiff.Entry)) (bytes : (Array Int)) (tag : Int) : (Option (Array Int)) := do
  let t'1 ← (Gen.projections.models.grid_tiff.find (α := α)) entries tag
  let entry := t'1
  let t'2 ← (if 0 ≤ entry.n ∧ entry.n ≤ (2 ^ 64 - 1) then Except.ok entry.n else Except.error ()).toOption
  let n := t'2
  if entry.kind = (3 : Int) then
    let t'3 ← (Gen.projections.models.grid_tiff.entry_shorts (α := α)) entries bytes tag
    return (← some (t'3.map (fun x => x)))
  if entry.kind ≠ (4 : Int) then
    return (← none)
  if n = (1 : Int) then
    return (← some #[entry.raw])
  let t'4 ← (if 0 ≤ entry.raw ∧ entry.raw ≤ (2 ^ 64 - 1) then Except.ok entry.raw else Except.error ()).toOption
  let start := t'4
  let mut out : (Array Int) := #[]
  for index in Rs.rangeI (0 : Int) n do
    let t'5 ← (Gen.projections.models.grid_tiff.u32_at (α := α)) bytes (start + (index * (4 : Int)))
    out := out.push t'5
  some out

@[nospecialize] def Gen.projections.models.grid_tiff.entry_usize {α : Type} [Num α] (entries : (Array Gen.projections.models.grid_tiff.Entry)) (bytes : (Array Int)) (tag : Int) : (Option Int) := do
  let t'1 ← (Gen.projections.models.grid_tiff.find (α := α)) entries tag
  let entry := t'1
  let mut t'2 : Int := default
  if (entry.n = (1 : Int)) ∧ ((entry.kind = (3 : Int)) ∨ (entry.kind = (4 : Int))) then
    if entry.kind = (3 : Int) then
      t'2 := Rs.bitAnd entry.raw (65535 : Int)
    else
      t'2 := entry.raw
  else
    let t'3 ← (Gen.projections.models.grid_tiff.entry_u32s (α := α)) entries bytes tag
    let values := t'3
    let t'4 ← Rs.getO values 0
    t'2 := t'4
  let value := t'2
  (if 0 ≤ value ∧ value ≤ (2 ^ 64 - 1) then Except.ok value else Except.error ()).toOption

@[nospecialize] def Gen.projections.models.grid_tiff.attr {α : Type} [Num α] (tag : String) (key : String) : (Option String) := do
  let needle := key ++ "=\""
  let t'1 ← Rs.find tag (Rs.pStr needle)
  let start := t'1 + (Rs.slen needle)
  let t'2 ← Rs.find (Rs.sliceStr tag start (Rs.slen tag)) (Rs.pChar '"')
  let end' := t'2 + start
  some (Rs.sliceStr tag start end')

@[nospecialize] def Gen.projections.models.grid_tiff.gdal_bands {α : Type} [Num α] (entries : (Array Gen.projections.models.grid_tiff.Entry)) (bytes : (Array Int)) (samples : Int) : ((Array String) × (Array String)) := Id.run do
  let mut desc := Array.replicate (Int.toNat samples) ""
  let mut unit := Array.replicate (Int.toNat samples) ""
  let some entry := (Gen.projections.models.grid_tiff.find (α := α)) entries (42112 : Int)
    | return (desc, unit)
  let mut t'1 : String := default
  if entry.kind ≠ (2 : Int) then
    return (desc, unit)
  else
    if entry.n ≤ (4 : Int) then
      return (desc, unit)
    else
      let start := (if 0 ≤ entry.raw ∧ entry.raw ≤ (2 ^ 64 - 1) then Except.ok entry.raw else Except.error ()).toOption.getD (0 : Int)
      let len := (if 0 ≤ (Rs.imax 0 (Rs.imin (2 ^ 32 - 1) (entry.n - (1 : Int)))) ∧ (Rs.imax 0 (Rs.imin (2 ^ 32 - 1) (entry.n - (1 : Int)))) ≤ (2 ^ 64 - 1) then Except.ok (Rs.imax 0 (Rs.imin (2 ^ 32 - 1) (entry.n - (1 : Int)))) else Except.error ()).toOption.getD (0 : Int)
      t'1 := ((if start ≤ (start + len) ∧ (start + len) ≤ Int.ofNat bytes.size then some (Rs.slice bytes start (start + len)) else none).bind (fun (slice : (Array Int)) => (Rs.fromUtf8 slice).toOption)).getD ""
  let text := t'1
  let mut rest := text
  for _ in [0:Rs.loopFuel] do
    let some start := Rs.find rest (Rs.pStr "<Item ")
      | break
    rest := Rs.sliceStr rest (start + (6 : Int)) (Rs.slen rest)
    let some end_tag := Rs.find rest (Rs.pChar '>')
      | break
    let tag := Rs.sliceStr rest 0 end_tag
    rest := Rs.sliceStr rest (end_tag + (1 : Int)) (Rs.slen rest)
    let some end_value := Rs.find rest (Rs.pChar '<')
      | break
    let value := Rs.sliceStr rest 0 end_value
    let some name := (Gen.projections.models.grid_tiff.attr (α := α)) tag "name"
      | break
    let sample := ((Gen.projections.models.grid_tiff.attr (α := α)) tag "sample").bind (fun (text'2 : String) => (Rs.parseInt 0 (2 ^ 64 - 1) text'2).toOption)
    let role := ((Gen.projections.models.grid_tiff.attr (α := α)) tag "role").getD ""
    match sample with
    | some sample'3 =>
      if sample'3 < samples then
        if (role = "description") ∨ (name = "DESCRIPTION") then
          desc := Rs.setIdx desc sample'3 value
        if (role = "unittype") ∨ (name = "UNITTYPE") then
          unit := Rs.setIdx unit sample'3 value
    | _ =>
      pure ()
  return (desc, unit)

end ProjModel
