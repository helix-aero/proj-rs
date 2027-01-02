-- Written by formal/extract from src/projdb_exe.rs. Do not edit.
import ProjModel.World

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.projdb_exe.CACHE_KIB {α : Type} [Num α] : Int :=
  (500 : Int)

structure Gen.projdb_exe.Default (α : Type) where
  version : Int
  file_size : Int
  max_path : Int
  open' : (Option ((Option String) → Int → (Int × Int)))
  delete : (Option ((Option String) → Int → Int))
  access : (Option ((Option String) → Int → (Int × Int)))
  full_pathname : (Option ((Option String) → Int → (Int × String)))
  randomness : (Option (Int → (Int × (Array Int))))
  sleep : (Option (Int → Int))
  current_time : (Option (Unit → (Int × α)))
deriving Inhabited

@[nospecialize] def Gen.projdb_exe.FILE_TEXT {α : Type} [Num α] : String :=
  "proj-rs-embedded"

@[nospecialize] def Gen.projdb_exe.REGISTERED {α : Type} [Num α] : (Option Bool) :=
  none

@[nospecialize] def Gen.projdb_exe.SQLITE_CANTOPEN {α : Type} [Num α] : Int :=
  (14 : Int)

@[nospecialize] def Gen.projdb_exe.SQLITE_ERROR {α : Type} [Num α] : Int :=
  (1 : Int)

@[nospecialize] def Gen.projdb_exe.SQLITE_IOCAP_IMMUTABLE {α : Type} [Num α] : Int :=
  (8192 : Int)

@[nospecialize] def Gen.projdb_exe.SQLITE_IOERR_ACCESS {α : Type} [Num α] : Int :=
  (3338 : Int)

@[nospecialize] def Gen.projdb_exe.SQLITE_IOERR_DELETE {α : Type} [Num α] : Int :=
  (2570 : Int)

@[nospecialize] def Gen.projdb_exe.SQLITE_IOERR_FSTAT {α : Type} [Num α] : Int :=
  (1802 : Int)

@[nospecialize] def Gen.projdb_exe.SQLITE_IOERR_READ {α : Type} [Num α] : Int :=
  (266 : Int)

@[nospecialize] def Gen.projdb_exe.SQLITE_IOERR_SHORT_READ {α : Type} [Num α] : Int :=
  (522 : Int)

@[nospecialize] def Gen.projdb_exe.SQLITE_IOERR_TRUNCATE {α : Type} [Num α] : Int :=
  (1546 : Int)

@[nospecialize] def Gen.projdb_exe.SQLITE_IOERR_WRITE {α : Type} [Num α] : Int :=
  (778 : Int)

@[nospecialize] def Gen.projdb_exe.SQLITE_NOTFOUND {α : Type} [Num α] : Int :=
  (12 : Int)

@[nospecialize] def Gen.projdb_exe.SQLITE_OK {α : Type} [Num α] : Int :=
  (0 : Int)

@[nospecialize] def Gen.projdb_exe.SQLITE_OPEN_READONLY {α : Type} [Num α] : Int :=
  (1 : Int)

structure Gen.projdb_exe.Vfs (α : Type) where
  file_size : Int
  max_path : Int
  name : String
  default' : (Gen.projdb_exe.Default α)
deriving Inhabited

@[nospecialize] def Gen.projdb_exe.inner {α : Type} [Num α] (vfs : (Gen.projdb_exe.Vfs α)) : (Gen.projdb_exe.Default α) :=
  vfs.default'

@[nospecialize] def Gen.projdb_exe.io_characteristics {α : Type} [Num α] : Int :=
  (Gen.projdb_exe.SQLITE_IOCAP_IMMUTABLE (α := α) : Int)

@[nospecialize] def Gen.projdb_exe.io_control {α : Type} [Num α] (u_op : Int) : Int :=
  (Gen.projdb_exe.SQLITE_NOTFOUND (α := α) : Int)

@[nospecialize] def Gen.projdb_exe.io_lock {α : Type} [Num α] (u_level : Int) : Int :=
  (Gen.projdb_exe.SQLITE_OK (α := α) : Int)

@[nospecialize] def Gen.projdb_exe.io_ok {α : Type} [Num α] : Int :=
  (Gen.projdb_exe.SQLITE_OK (α := α) : Int)

@[nospecialize] def Gen.projdb_exe.io_reserved {α : Type} [Num α] : (Int × Int) :=
  ((Gen.projdb_exe.SQLITE_OK (α := α) : Int), (0 : Int))

@[nospecialize] def Gen.projdb_exe.io_sync {α : Type} [Num α] (u_flags : Int) : Int :=
  (Gen.projdb_exe.SQLITE_OK (α := α) : Int)

@[nospecialize] def Gen.projdb_exe.io_truncate {α : Type} [Num α] (u_size : Int) : Int :=
  (Gen.projdb_exe.SQLITE_IOERR_TRUNCATE (α := α) : Int)

@[nospecialize] def Gen.projdb_exe.io_write {α : Type} [Num α] : Int :=
  (Gen.projdb_exe.SQLITE_IOERR_WRITE (α := α) : Int)

@[nospecialize] def Gen.projdb_exe.is_embedded {α : Type} [Num α] (name : (Option String)) : Bool :=
  match name with | some name'1 => decide (name'1 = (Gen.projdb_exe.FILE_TEXT (α := α) : String)) | none => false

@[nospecialize] def Gen.projdb_exe.register {α : Type} [Num α] (default' : (Option (Gen.projdb_exe.Default α))) : (Option (Gen.projdb_exe.Vfs α)) := do
  let t'1 ← default'
  let default''2 := t'1
  if default''2.version < (1 : Int) then
    return (← none)
  let own_size := (8 : Int)
  some ({ file_size := Rs.imax default''2.file_size own_size, max_path := default''2.max_path, name := "proj-rs-exe", default' := default''2 } : (Gen.projdb_exe.Vfs α))

@[nospecialize] def Gen.projdb_exe.x_access {α : Type} [Num α] (vfs : (Gen.projdb_exe.Vfs α)) (name : (Option String)) (flags : Int) : (Int × Int) :=
  (let default' := (Gen.projdb_exe.inner (α := α)) vfs; match default'.access with | some access => access name flags | none => ((Gen.projdb_exe.SQLITE_IOERR_ACCESS (α := α) : Int), (0 : Int)))

@[nospecialize] def Gen.projdb_exe.x_current_time {α : Type} [Num α] (vfs : (Gen.projdb_exe.Vfs α)) : (Int × α) :=
  (let default' := (Gen.projdb_exe.inner (α := α)) vfs; match default'.current_time with | some time => time () | none => ((Gen.projdb_exe.SQLITE_ERROR (α := α) : Int), (0.0 : α)))

@[nospecialize] def Gen.projdb_exe.x_delete {α : Type} [Num α] (vfs : (Gen.projdb_exe.Vfs α)) (name : (Option String)) (sync : Int) : Int :=
  (let default' := (Gen.projdb_exe.inner (α := α)) vfs; match default'.delete with | some own => own name sync | none => (Gen.projdb_exe.SQLITE_IOERR_DELETE (α := α) : Int))

@[nospecialize] def Gen.projdb_exe.x_full_pathname {α : Type} [Num α] (vfs : (Gen.projdb_exe.Vfs α)) (name : (Option String)) (size : Int) : (Int × String) := Id.run do
  if ((Gen.projdb_exe.is_embedded (α := α)) name) = true then
    let bytes := (Rs.slen (Gen.projdb_exe.FILE_TEXT (α := α) : String)) + (1 : Int)
    if (size ≥ (0 : Int)) ∧ ((Rs.wrapU 64 size) ≥ bytes) then
      return ((Gen.projdb_exe.SQLITE_OK (α := α) : Int), (Gen.projdb_exe.FILE_TEXT (α := α) : String))
    return ((Gen.projdb_exe.SQLITE_CANTOPEN (α := α) : Int), "")
  let default' := (Gen.projdb_exe.inner (α := α)) vfs
  match default'.full_pathname with
  | some full =>
    return full name size
  | none =>
    return ((Gen.projdb_exe.SQLITE_CANTOPEN (α := α) : Int), "")

@[nospecialize] def Gen.projdb_exe.x_open {α : Type} [Num α] (vfs : (Gen.projdb_exe.Vfs α)) (name : (Option String)) (flags : Int) : (Int × Int) := Id.run do
  if ((Gen.projdb_exe.is_embedded (α := α)) name) = true then
    if (Rs.bitAnd flags (Gen.projdb_exe.SQLITE_OPEN_READONLY (α := α) : Int)) = (0 : Int) then
      return ((Gen.projdb_exe.SQLITE_CANTOPEN (α := α) : Int), (0 : Int))
    return ((Gen.projdb_exe.SQLITE_OK (α := α) : Int), (Gen.projdb_exe.SQLITE_OPEN_READONLY (α := α) : Int))
  let default' := (Gen.projdb_exe.inner (α := α)) vfs
  match default'.open' with
  | some open' =>
    return open' name flags
  | none =>
    return ((Gen.projdb_exe.SQLITE_CANTOPEN (α := α) : Int), (0 : Int))

@[nospecialize] def Gen.projdb_exe.x_randomness {α : Type} [Num α] (vfs : (Gen.projdb_exe.Vfs α)) (size : Int) : (Int × (Array Int)) :=
  (let default' := (Gen.projdb_exe.inner (α := α)) vfs; match default'.randomness with | some random => random size | none => ((0 : Int), #[]))

@[nospecialize] def Gen.projdb_exe.x_sleep {α : Type} [Num α] (vfs : (Gen.projdb_exe.Vfs α)) (micros : Int) : Int :=
  (let default' := (Gen.projdb_exe.inner (α := α)) vfs; match default'.sleep with | some own => own micros | none => (0 : Int))

end ProjModel
