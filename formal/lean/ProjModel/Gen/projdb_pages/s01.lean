-- Written by formal/extract from src/projdb_pages.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.outside.s00
import ProjModel.Gen.projdb_pages.s00

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

structure Gen.projdb_pages.Group where
  id' : Int
  decoder : Gen.outside.DecompressorOxide
  window : (Array Int)
  dictionary : Int
deriving Inhabited, Repr, DecidableEq

structure Gen.projdb_pages.Pages where
  bytes : (Array Int)
  file : (Option (Gen.outside.File × Int))
  count : Int
  groups : Int
  len : Int
  triggers : Int
  ready : (Array Gen.projdb_pages.Group)
deriving Inhabited, Repr, DecidableEq

@[nospecialize] def Gen.projdb_pages.Pages.data {α : Type} [Num α] (self : Gen.projdb_pages.Pages) : Int :=
  (Gen.projdb_pages.HEADER (α := α) : Int) + ((4 : Int) * ((self.count + ((2 : Int) * self.groups)) + (2 : Int)))

@[nospecialize] def Gen.projdb_pages.Pages.in_place {α : Type} [Num α] (bytes : (Array Int)) : (Option Gen.projdb_pages.Pages) := do
  let t'1 ← (Gen.projdb_pages.number (α := α)) bytes (8 : Int)
  let t'2 ← (Gen.projdb_pages.number (α := α)) bytes (12 : Int)
  let t'3 ← (Gen.projdb_pages.long (α := α)) bytes (16 : Int)
  let t'4 ← (Gen.projdb_pages.long (α := α)) bytes (24 : Int)
  let pages := ({ bytes := bytes, file := none, count := t'1, groups := t'2, len := t'3, triggers := t'4, ready := #[] } : Gen.projdb_pages.Pages)
  let t'5 ← if 0 ≤ (4 : Int) ∧ (4 : Int) ≤ Int.ofNat bytes.size then some (Rs.slice bytes 0 (4 : Int)) else none
  let mut t'6 : Bool := decide (t'5 = (Gen.projdb_pages.MAGIC (α := α) : (Array Int)))
  if t'6 then
    let t'7 ← (Gen.projdb_pages.number (α := α)) bytes (4 : Int)
    t'6 := decide (t'7 = (Gen.projdb_pages.PAGE (α := α) : Int))
  let mut t'8 : Bool := t'6
  if t'8 then
    let t'9 ← Rs.checkedI 0 (2 ^ 64 - 1) (pages.count * (Gen.projdb_pages.PAGE (α := α) : Int))
    t'8 := decide (t'9 = pages.len)
  let valid := t'8 && (decide ((Int.ofNat bytes.size) ≥ (Gen.projdb_pages.Pages.data (α := α) pages)))
  if valid then some pages else none

@[nospecialize] def Gen.projdb_pages.locate {α : Type} [Num α] (bytes : (Array Int)) : (Option (Gen.outside.File × Int)) := do
  let start := (Gen.outside.address_of (α := α)) bytes
  let t'1 ← Rs.checkedI 0 (2 ^ 64 - 1) (start + (Int.ofNat bytes.size))
  let end' := t'1
  let t'2 ← ((Gen.outside.read_to_string (α := α)) "/proc/self/maps").toOption
  let maps := t'2
  let t'3 ← (Rs.lines maps).findSome? (fun (line : String) => (Gen.projdb_pages.mapping (α := α)) line start end')
  let (path, offset, inode) := t'3
  if ((inode = (0 : Int)) ∨ (¬ ((Rs.startsWith path (Rs.pChar '/')) = true))) ∨ ((Rs.endsWith path (Rs.pStr " (deleted)")) = true) then
    return (← none)
  let t'4 ← ((Gen.outside.File.open' (α := α)) path).toOption
  let file := t'4
  if ((Gen.outside.inode (α := α)) path) ≠ inode then
    return (← none)
  let len := Int.ofNat bytes.size
  let page := Rs.imin (Int.ofNat bytes.size) (4096 : Int)
  let first := match Gen.outside.File.read_exact_at (α := α) file page offset with | .ok buffer => decide (buffer = (Rs.slice bytes (0 : Int) page)) | .error _ => false
  let last := match Gen.outside.File.read_exact_at (α := α) file page (offset + (len - page)) with | .ok buffer => decide (buffer = (Rs.slice bytes ((Int.ofNat bytes.size) - page) (Int.ofNat bytes.size))) | .error _ => false
  if (first && last) then some (file, offset) else none

@[nospecialize] def Gen.projdb_pages.Pages.parse {α : Type} [Num α] (bytes : (Array Int)) : (Option Gen.projdb_pages.Pages) := do
  let t'1 ← (Gen.projdb_pages.Pages.in_place (α := α)) bytes
  let pages := t'1
  let pages'2 := ({ pages with file := (Gen.projdb_pages.locate (α := α)) bytes } : Gen.projdb_pages.Pages)
  some pages'2

@[nospecialize] def Gen.projdb_pages.inflate {α : Type} [Num α] (decoder : Gen.outside.DecompressorOxide) (stream : (Array Int)) (out : (Array Int)) (from' : Int) : ((Option Int) × Gen.outside.DecompressorOxide × (Array Int)) := Id.run do
  let mut decoder := decoder
  let mut out := out
  let flags := (Gen.outside.TINFL_FLAG_USING_NON_WRAPPING_OUTPUT_BUF (α := α) : Int)
  let (t'1, t'2, t'3) := Gen.outside.decompress (α := α) decoder stream out from' flags
  decoder := t'2
  out := t'3
  let (status, _, written) := t'1
  return (if (decide (status = Gen.outside.TINFLStatus.Done)) then some written else none, decoder, out)

@[nospecialize] def Gen.projdb_pages.Group.decode {α : Type} [Num α] (self : Gen.projdb_pages.Group) (body : (Array Int)) (index : Int) (out : (Array Int)) : ((Option Unit) × Gen.projdb_pages.Group × (Array Int)) := Id.run do
  let mut self := self
  let mut out := out
  let mut decoder := self.decoder
  let (t'1, t'2, t'3) := Gen.projdb_pages.inflate (α := α) decoder body self.window self.dictionary
  decoder := t'2
  self := ({ self with window := t'3 } : Gen.projdb_pages.Group)
  let some t'4 := t'1
    | return (none, self, out)
  let written := t'4
  let some t'5 := if self.dictionary ≤ (Int.ofNat self.window.size) ∧ (Int.ofNat self.window.size) ≤ Int.ofNat self.window.size then some (Rs.slice self.window self.dictionary (Int.ofNat self.window.size)) else none
    | return (none, self, out)
  let page := t'5
  if (written ≠ (Int.ofNat page.size)) ∨ (written ≠ (Int.ofNat out.size)) then
    return (none, self, out)
  out := page
  let (t'6, t'7) := Gen.projdb_pages.unfilter (α := α) index page out
  out := t'7
  return (t'6, self, out)

@[nospecialize] def Gen.projdb_pages.Pages.half_entry {α : Type} [Num α] (self : Gen.projdb_pages.Pages) (index : Int) : (Option (Int × Int)) := do
  let t'1 ← (Gen.projdb_pages.number (α := α)) self.bytes ((Gen.projdb_pages.HEADER (α := α) : Int) + ((4 : Int) * index))
  let raw := t'1
  some (Rs.shr raw (24 : Int), (Gen.projdb_pages.Pages.data (α := α) self) + (Rs.bitAnd raw (16777215 : Int)))

@[nospecialize] def Gen.projdb_pages.Pages.entry {α : Type} [Num α] (self : Gen.projdb_pages.Pages) (index : Int) : (Option (Int × Int × Int)) := do
  let t'1 ← Gen.projdb_pages.Pages.half_entry (α := α) self index
  let (group, from') := t'1
  let t'2 ← Gen.projdb_pages.Pages.half_entry (α := α) self (index + (1 : Int))
  let (_, to) := t'2
  some (group, from', to)

@[nospecialize] def Gen.projdb_pages.Pages.give_back {α : Type} [Num α] (self : Gen.projdb_pages.Pages) (group : Gen.projdb_pages.Group) : (Array Gen.projdb_pages.Group) := Id.run do
  let mut ready : (Array Gen.projdb_pages.Group) := (.ok self.ready : Except Unit _).toOption.getD default
  if (ready.any (fun (other : Gen.projdb_pages.Group) => decide (other.id' = group.id'))) = true then
    return ready
  if (Int.ofNat ready.size) = (Gen.projdb_pages.READY (α := α) : Int) then
    let t'1 := (0 : Int)
    let t'2 := Rs.idx ready t'1
    ready := ready.eraseIdxIfInBounds t'1.toNat
  ready := ready.push group
  return ready

@[nospecialize] def Gen.projdb_pages.Pages.stream {α : Type} [Num α] (self : Gen.projdb_pages.Pages) (from' : Int) (to : Int) : (Option (Array Int)) := do
  match self.file with
  | some (file, base) =>
    let t'2 ← Rs.checkedI 0 (2 ^ 64 - 1) (to - from')
    let len := t'2
    if len > (Gen.projdb_pages.STREAM (α := α) : Int) then
      return (← none)
    return (← (Gen.outside.File.read_exact_at (α := α) file len (base + from')).toOption)
  | _ =>
    pure ()
  if from' ≤ to ∧ to ≤ Int.ofNat self.bytes.size then some (Rs.slice self.bytes from' to) else none

@[nospecialize] def Gen.projdb_pages.Pages.group {α : Type} [Num α] (self : Gen.projdb_pages.Pages) (id' : Int) : (Option Gen.projdb_pages.Group) := do
  if id' ≥ self.groups then
    return (← none)
  let t'1 ← Gen.projdb_pages.Pages.entry (α := α) self ((self.count + ((2 : Int) * id')) + (1 : Int))
  let (_, from', to) := t'1
  let mut window := Array.replicate (Int.toNat ((Gen.projdb_pages.DICTIONARY (α := α) : Int) + (Gen.projdb_pages.PAGE (α := α) : Int))) (0 : Int)
  let t'2 ← Gen.projdb_pages.Pages.stream (α := α) self from' to
  let body := t'2
  let mut fresh : Gen.outside.DecompressorOxide := (default : Gen.outside.DecompressorOxide)
  let (t'3, t'4, t'5) := Gen.projdb_pages.inflate (α := α) fresh body window (0 : Int)
  fresh := t'4
  window := t'5
  let some t'6 := t'3
    | none
  let dictionary := t'6
  window := Rs.slice window 0 (dictionary + (Gen.projdb_pages.PAGE (α := α) : Int))
  let t'7 ← Gen.projdb_pages.Pages.entry (α := α) self (self.count + ((2 : Int) * id'))
  let (_, from''8, to'9) := t'7
  let mut decoder : Gen.outside.DecompressorOxide := (default : Gen.outside.DecompressorOxide)
  let t'10 ← Gen.projdb_pages.Pages.stream (α := α) self from''8 to'9
  let header := t'10
  let flags := Rs.bitOr (Gen.outside.TINFL_FLAG_HAS_MORE_INPUT (α := α) : Int) (Gen.outside.TINFL_FLAG_USING_NON_WRAPPING_OUTPUT_BUF (α := α) : Int)
  let (t'11, t'12, t'13) := Gen.outside.decompress (α := α) decoder header window dictionary flags
  decoder := t'12
  window := t'13
  let (status, read, written) := t'11
  let ready := ((decide (status = Gen.outside.TINFLStatus.NeedsMoreInput)) && (decide (read = (Int.ofNat header.size)))) && (decide (written = (0 : Int)))
  if ¬ (ready = true) then
    return (← none)
  some ({ id' := id', decoder := decoder, window := window, dictionary := dictionary } : Gen.projdb_pages.Group)

@[nospecialize] def Gen.projdb_pages.Pages.take {α : Type} [Num α] (self : Gen.projdb_pages.Pages) (id' : Int) : (Option Gen.projdb_pages.Group) := do
  let mut ready : (Array Gen.projdb_pages.Group) := (.ok self.ready : Except Unit _).toOption.getD default
  let t'1 ← (ready.reverse.findIdx? (fun (group : Gen.projdb_pages.Group) => decide (group.id' = id'))).map fun k => Int.ofNat ready.size - 1 - k
  let at' := t'1
  let t'2 := at'
  let t'3 := Rs.idx ready t'2
  ready := ready.eraseIdxIfInBounds t'2.toNat
  some t'3

@[nospecialize] def Gen.projdb_pages.Pages.decode {α : Type} [Num α] (self : Gen.projdb_pages.Pages) (index : Int) (out : (Array Int)) : ((Option Unit) × (Array Int)) := Id.run do
  let mut out := out
  if index ≥ self.count then
    return (none, out)
  let some t'1 := Gen.projdb_pages.Pages.entry (α := α) self index
    | return (none, out)
  let (id', from', to) := t'1
  let mut t'2 : Gen.projdb_pages.Group := default
  match Gen.projdb_pages.Pages.take (α := α) self id' with
  | some group =>
    t'2 := group
  | none =>
    let some t'3 := Gen.projdb_pages.Pages.group (α := α) self id'
      | return (none, out)
    t'2 := t'3
  let mut group := t'2
  let some t'4 := Gen.projdb_pages.Pages.stream (α := α) self from' to
    | return (none, out)
  let body := t'4
  let (t'5, t'6, t'7) := Gen.projdb_pages.Group.decode (α := α) group body index out
  group := t'6
  out := t'7
  let decoded := t'5
  return (decoded, out)

@[nospecialize] def Gen.projdb_pages.Pages.read {α : Type} [Num α] (self : Gen.projdb_pages.Pages) (offset : Int) (out : (Array Int)) : ((Option Unit) × (Array Int)) := Id.run do
  let mut offset := offset
  let mut out := out
  let mut at' := (0 : Int)
  for _ in [0:Rs.loopFuel] do
    if ¬ (at' < (Int.ofNat out.size)) then break
    let (index, inside) := (Int.tdiv offset (Gen.projdb_pages.PAGE (α := α) : Int), Int.tmod offset (Gen.projdb_pages.PAGE (α := α) : Int))
    let take := Rs.imin ((Gen.projdb_pages.PAGE (α := α) : Int) - inside) ((Int.ofNat out.size) - at')
    let mut page := Array.replicate (Int.toNat (Gen.projdb_pages.PAGE (α := α) : Int)) (0 : Int)
    let (t'1, t'2) := Gen.projdb_pages.Pages.decode (α := α) self index page
    page := t'2
    let some t'3 := t'1
      | return (none, out)
    for slot in Rs.rangeI (0 : Int) take do
      out := Rs.setIdx out (at' + slot) (Rs.idx page (inside + slot))
    offset := offset + take
    at' := at' + take
  return (some (), out)

@[nospecialize] def Gen.projdb_pages.Pages.whole {α : Type} [Num α] (self : Gen.projdb_pages.Pages) : (Option (Array Int)) := do
  let mut image := Array.replicate (Int.toNat self.len) (0 : Int)
  let (t'1, t'2) := Gen.projdb_pages.Pages.read (α := α) self (0 : Int) image
  image := t'2
  let some t'3 := t'1
    | none
  some image

@[nospecialize] def Gen.projdb_pages.inflate_whole {α : Type} [Num α] (stream : (Array Int)) (out : (Array Int)) : ((Option Unit) × (Array Int)) := Id.run do
  let mut out := out
  let mut fresh : Gen.outside.DecompressorOxide := (default : Gen.outside.DecompressorOxide)
  let (t'1, t'2, t'3) := Gen.projdb_pages.inflate (α := α) fresh stream out (0 : Int)
  fresh := t'2
  out := t'3
  let some t'4 := t'1
    | return (none, out)
  let written := t'4
  return (if (decide (written = (Int.ofNat out.size))) then some () else none, out)

@[nospecialize] def Gen.projdb_pages.Pages.triggers' {α : Type} [Num α] (self : Gen.projdb_pages.Pages) : (Option String) := do
  let t'1 ← Gen.projdb_pages.Pages.entry (α := α) self (self.count + ((2 : Int) * self.groups))
  let (_, from', to) := t'1
  let mut text := Array.replicate (Int.toNat self.triggers) (0 : Int)
  let t'2 ← if from' ≤ to ∧ to ≤ Int.ofNat self.bytes.size then some (Rs.slice self.bytes from' to) else none
  let (t'3, t'4) := Gen.projdb_pages.inflate_whole (α := α) t'2 text
  text := t'4
  let some t'5 := t'3
    | none
  (Rs.fromUtf8 text).toOption

@[nospecialize] def Gen.projdb_pages.Pages.len' {α : Type} [Num α] (self : Gen.projdb_pages.Pages) : Int :=
  self.len

end ProjModel
