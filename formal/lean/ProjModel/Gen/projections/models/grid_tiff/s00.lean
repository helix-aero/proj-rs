-- Written by formal/extract from src/projections/models/grid_tiff.rs. Do not edit.
import ProjModel.World

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

structure Gen.projections.models.grid_tiff.Bands (α : Type) where
  desc : (Array String)
  unit : (Array String)
  scale : (Array α)
  offset : (Array α)
deriving Inhabited

@[nospecialize] def Gen.projections.models.grid_tiff.DEFLATE_MOST {α : Type} [Num α] : Int :=
  (1032 : Int)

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

@[nospecialize] def Gen.projections.models.grid_tiff.OPTIONAL_TAGS {α : Type} [Num α] : (Array Int) :=
  #[(277 : Int), (278 : Int), (322 : Int), (323 : Int), (34264 : Int), (34735 : Int), (42112 : Int), (42113 : Int)]

@[nospecialize] def Gen.projections.models.grid_tiff.cut_off {α : Type} [Num α] (entry : Gen.projections.models.grid_tiff.Entry) (bytes : (Array Int)) : Bool := Id.run do
  let mut t'1 : Int := default
  match entry.kind with
  | 2 =>
    t'1 := (1 : Int)
  | 3 =>
    t'1 := (2 : Int)
  | 4 =>
    t'1 := (4 : Int)
  | 12 =>
    t'1 := (8 : Int)
  | _ =>
    return false
  let item := t'1
  let size := item * entry.n
  return ((decide (size > (4 : Int))) && ((Gen.projections.models.grid_tiff.OPTIONAL_TAGS (α := α) : (Array Int)).contains entry.tag)) && (!((Option.map (fun (end' : Int) => decide (end' ≤ (Int.ofNat bytes.size))) (if 0 ≤ (entry.raw + size) ∧ (entry.raw + size) ≤ (2 ^ 64 - 1) then Except.ok (entry.raw + size) else Except.error ()).toOption).getD false))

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

@[nospecialize] def Gen.projections.models.grid_tiff.ascii {α : Type} [Num α] (entries : (Array Gen.projections.models.grid_tiff.Entry)) (bytes : (Array Int)) (tag : Int) : (Option String) := do
  let t'1 ← (Gen.projections.models.grid_tiff.find (α := α)) entries tag
  let entry := t'1
  if entry.kind ≠ (2 : Int) then
    return (← none)
  let t'2 ← (if 0 ≤ entry.n ∧ entry.n ≤ (2 ^ 64 - 1) then Except.ok entry.n else Except.error ()).toOption
  let len := t'2
  let mut raw : (Array Int) := #[]
  if len ≤ (4 : Int) then
    for slot in Rs.rangeI (0 : Int) entry.n do
      let t'3 ← (if 0 ≤ (Rs.bitAnd (Rs.shr entry.raw ((8 : Int) * slot)) (255 : Int)) ∧ (Rs.bitAnd (Rs.shr entry.raw ((8 : Int) * slot)) (255 : Int)) ≤ (2 ^ 8 - 1) then Except.ok (Rs.bitAnd (Rs.shr entry.raw ((8 : Int) * slot)) (255 : Int)) else Except.error ()).toOption
      raw := raw.push t'3
  else
    let t'4 ← (if 0 ≤ entry.raw ∧ entry.raw ≤ (2 ^ 64 - 1) then Except.ok entry.raw else Except.error ()).toOption
    let start := t'4
    let t'5 ← Rs.checkedI 0 (2 ^ 64 - 1) (start + len)
    let t'6 ← if start ≤ t'5 ∧ t'5 ≤ Int.ofNat bytes.size then some (Rs.slice bytes start t'5) else none
    raw := raw ++ t'6
  let t'7 ← (Rs.fromUtf8 raw).toOption
  let text := t'7
  some (Rs.trimEndMatches text (Rs.pChar '\x00'))

@[nospecialize] def Gen.projections.models.grid_tiff.attr {α : Type} [Num α] (tag : String) (key : String) : (Option String) := do
  let needle := key ++ "=\""
  let t'1 ← Rs.find tag (Rs.pStr needle)
  let start := t'1 + (Rs.slen needle)
  let t'2 ← Rs.find (Rs.sliceStr tag start (Rs.slen tag)) (Rs.pChar '"')
  let end' := t'2 + start
  some (Rs.sliceStr tag start end')

@[nospecialize] def Gen.projections.models.grid_tiff.gdal_bands {α : Type} [Num α] (entries : (Array Gen.projections.models.grid_tiff.Entry)) (bytes : (Array Int)) (samples : Int) : (Gen.projections.models.grid_tiff.Bands α) := Id.run do
  let mut bands := ({ desc := Array.replicate (Int.toNat samples) "", unit := Array.replicate (Int.toNat samples) "", scale := Array.replicate (Int.toNat samples) (1.0 : α), offset := Array.replicate (Int.toNat samples) (0.0 : α) } : (Gen.projections.models.grid_tiff.Bands α))
  let text : String := ((Gen.projections.models.grid_tiff.ascii (α := α)) entries bytes (42112 : Int)).getD default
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
    let sample := ((Gen.projections.models.grid_tiff.attr (α := α)) tag "sample").bind (fun (text'1 : String) => (Rs.parseInt 0 (2 ^ 64 - 1) text'1).toOption)
    let role := ((Gen.projections.models.grid_tiff.attr (α := α)) tag "role").getD ""
    match sample with
    | some sample'2 =>
      if sample'2 < samples then
        if (role = "description") ∨ (name = "DESCRIPTION") then
          bands := ({ bands with desc := Rs.setIdx bands.desc sample'2 value } : (Gen.projections.models.grid_tiff.Bands α))
        if (role = "unittype") ∨ (name = "UNITTYPE") then
          bands := ({ bands with unit := Rs.setIdx bands.unit sample'2 value } : (Gen.projections.models.grid_tiff.Bands α))
        if role = "scale" then
          bands := ({ bands with scale := Rs.setIdx bands.scale sample'2 ((Rs.parseF (Rs.trim value) : Except Unit α).toOption.getD (1.0 : α)) } : (Gen.projections.models.grid_tiff.Bands α))
        if role = "offset" then
          bands := ({ bands with offset := Rs.setIdx bands.offset sample'2 ((Rs.parseF (Rs.trim value) : Except Unit α).toOption.getD (0.0 : α)) } : (Gen.projections.models.grid_tiff.Bands α))
    | _ =>
      pure ()
  return bands

@[nospecialize] def Gen.projections.models.grid_tiff.gdal_nodata {α : Type} [Num α] (entries : (Array Gen.projections.models.grid_tiff.Entry)) (bytes : (Array Int)) : (Option α) := do
  let t'1 ← (Gen.projections.models.grid_tiff.ascii (α := α)) entries bytes (42113 : Int)
  let t'2 ← (Rs.parseF (Rs.trim t'1) : Except Unit α).toOption
  let value := t'2
  some (Num.toF32 value)

@[nospecialize] def Gen.projections.models.grid_tiff.scaled {α : Type} [Num α] (value : α) (scale : α) (offset : α) : α :=
  if (Num.eq scale (1.0 : α)) ∧ (Num.eq offset (0.0 : α)) then value else (Num.toF32 ((value * scale) + offset))

end ProjModel
