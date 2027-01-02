-- Written by formal/extract from src/projdb_exe.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.outside.s00
import ProjModel.Gen.projdb_exe.s00
import ProjModel.Gen.projdb_pages.s01

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.projdb_exe.open' {α : Type} [Num α] (pages : (Array Int)) : (Option (Gen.outside.Connection α)) := do
  let t'1 ← (Gen.projdb_pages.Pages.parse (α := α)) pages
  let u_source := t'1
  if ¬ (((Gen.outside.has_vfs (α := α)) "proj-rs-exe") = true) then
    return (← none)
  let flags := Rs.bitOr (Rs.bitOr (Gen.outside.OpenFlags.SQLITE_OPEN_READ_ONLY (α := α) : Int) (Gen.outside.OpenFlags.SQLITE_OPEN_URI (α := α) : Int)) (Gen.outside.OpenFlags.SQLITE_OPEN_NO_MUTEX (α := α) : Int)
  let uri := "file:proj-rs-embedded?immutable=1&cache=shared"
  let t'2 ← ((Gen.outside.Connection.open_with_flags_and_vfs (α := α)) uri flags "proj-rs-exe").toOption
  let connection := t'2
  let t'3 ← (Gen.outside.Connection.pragma_update (α := α) connection none "cache_size" "-500").toOption
  some connection

@[nospecialize] def Gen.projdb_exe.SOURCE {α : Type} [Num α] : (Option (Option Gen.projdb_pages.Pages)) :=
  none

@[nospecialize] def Gen.projdb_exe.io_read {α : Type} [Num α] (source : (Option Gen.projdb_pages.Pages)) (buffer : (Array Int)) (amount : Int) (offset : Int) : (Int × (Array Int)) := Id.run do
  let some source'1 := source
    | return ((Gen.projdb_exe.SQLITE_IOERR_READ (α := α) : Int), buffer)
  if (amount < (0 : Int)) ∨ (offset < (0 : Int)) then
    return ((Gen.projdb_exe.SQLITE_IOERR_READ (α := α) : Int), buffer)
  let amount'3 := Rs.wrapU 64 amount
  let offset'4 := Rs.wrapU 64 offset
  let available := Rs.imax 0 (Rs.imin (2 ^ 64 - 1) ((Gen.projdb_pages.Pages.len' (α := α) source'1) - offset'4))
  let count := Rs.imin amount'3 available
  let mut head := Rs.slice buffer (0 : Int) count
  let (t'5, t'6) := Gen.projdb_pages.Pages.read (α := α) source'1 offset'4 head
  head := t'6
  if t'5.isNone = true then
    head := head ++ (Rs.slice buffer count (Int.ofNat buffer.size))
    return ((Gen.projdb_exe.SQLITE_IOERR_READ (α := α) : Int), head)
  if amount'3 = count then
    return ((Gen.projdb_exe.SQLITE_OK (α := α) : Int), head)
  head := Rs.slice head 0 amount'3 ++ Array.replicate (amount'3.toNat - head.size) (0 : Int)
  return ((Gen.projdb_exe.SQLITE_IOERR_SHORT_READ (α := α) : Int), head)

@[nospecialize] def Gen.projdb_exe.io_size {α : Type} [Num α] (source : (Option Gen.projdb_pages.Pages)) : (Int × Int) := Id.run do
  let some source'1 := source
    | return ((Gen.projdb_exe.SQLITE_IOERR_FSTAT (α := α) : Int), (0 : Int))
  match if (-(2 ^ 63)) ≤ (Gen.projdb_pages.Pages.len' (α := α) source'1) ∧ (Gen.projdb_pages.Pages.len' (α := α) source'1) ≤ (2 ^ 63 - 1) then Except.ok (Gen.projdb_pages.Pages.len' (α := α) source'1) else Except.error () with
  | .ok len =>
    return ((Gen.projdb_exe.SQLITE_OK (α := α) : Int), len)
  | .error _ =>
    return ((Gen.projdb_exe.SQLITE_IOERR_FSTAT (α := α) : Int), (0 : Int))

end ProjModel
