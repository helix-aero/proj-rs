import ProjProofs.Reals
import ProjModel.Gen.projdb_exe.s00
import ProjModel.Gen.projdb_exe.s02
import ProjModel.Gen.projdb_pages.s01

/-! # `projdb_exe`: the VFS in front of the default one -/

namespace ProjModel.T4Vfs

open Gen.projdb_exe

variable {α : Type} [Num α]

/-- A VFS is made exactly when there is a default one of version 1 at least. It asks for a file at least as large as that of
the default VFS and as a pointer, takes its longest path, and the default VFS is what `inner` gives back. -/
theorem t4_register (d : Option (Default α)) (v : Vfs α) :
    (register d = some v ↔ ∃ d0, d = some d0 ∧ 1 ≤ d0.version ∧ v = ⟨max d0.file_size 8, d0.max_path, "proj-rs-exe", d0⟩)
    ∧ (register d = some v → d = some (inner v)) := by
  have h : register d = some v ↔ ∃ d0, d = some d0 ∧ 1 ≤ d0.version
      ∧ v = ⟨max d0.file_size 8, d0.max_path, "proj-rs-exe", d0⟩ := by
    unfold register
    cases d with
    | none => simp
    | some d0 =>
      simp only [Option.bind_eq_bind, Option.bind_some, Option.some.injEq, exists_eq_left']
      by_cases c : d0.version < 1
      · rw [if_pos c]
        constructor
        · intro h; cases h
        · rintro ⟨h, -⟩; omega
      · rw [if_neg c]
        constructor
        · intro h; cases h; exact ⟨by omega, rfl⟩
        · rintro ⟨-, rfl⟩; rfl
  refine ⟨h, fun r => ?_⟩
  obtain ⟨d0, rfl, -, rfl⟩ := h.1 r
  rfl

/-- Only the name `proj-rs-embedded` is that of the embedded file: neither no name nor any other. -/
theorem t4_is_embedded (name : Option String) : is_embedded (α := α) name = true ↔ name = some "proj-rs-embedded" := by
  unfold is_embedded
  cases name with
  | none => simp
  | some s => simp only [decide_eq_true_eq, Option.some.injEq]; rfl

/-- `xOpen`. The embedded file opens read only: with the read only flag, the answer is `SQLITE_OK` and that flag, without it
`SQLITE_CANTOPEN` (14). Every other name goes to the default VFS, with the same flags, and its answer comes back as it is. -/
theorem t4_x_open (v : Vfs α) (name : Option String) (flags : Int) (hf : 0 ≤ flags) :
    (name = some "proj-rs-embedded" → x_open v name flags = if flags % 2 = 0 then (14, 0) else (0, 1))
    ∧ (name ≠ some "proj-rs-embedded" → x_open v name flags = match v.default'.open' with
      | some f => f name flags
      | none => (14, 0)) := by
  unfold x_open
  constructor
  · intro h
    rw [if_pos ((t4_is_embedded (α := α) name).2 h)]
    have e : Rs.bitAnd flags (SQLITE_OPEN_READONLY (α := α)) = flags % 2 := by
      unfold Rs.bitAnd
      rw [show (SQLITE_OPEN_READONLY (α := α)).toNat = 2 ^ 1 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
      simp only [Int.ofNat_eq_natCast]; omega
    rw [e]
    split_ifs <;> rfl
  · intro h
    rw [if_neg (fun c => h ((t4_is_embedded (α := α) name).1 c))]
    show Id.run (match v.default'.open' with | some _ => _ | none => _) = _
    cases v.default'.open' <;> rfl

/-- `xFullPathname`. The embedded file is its own full name when the 17 bytes of the name and its zero fit, else
`SQLITE_CANTOPEN`. Every other name goes to the default VFS, with the same room, and its answer comes back as it is. -/
theorem t4_x_full_pathname (v : Vfs α) (name : Option String) (size : Int) (hs : size < 2 ^ 31) :
    (name = some "proj-rs-embedded" → x_full_pathname v name size = if 17 ≤ size then (0, "proj-rs-embedded") else (14, ""))
    ∧ (name ≠ some "proj-rs-embedded" → x_full_pathname v name size = match v.default'.full_pathname with
      | some f => f name size
      | none => (14, "")) := by
  unfold x_full_pathname
  constructor
  · intro h
    rw [if_pos ((t4_is_embedded (α := α) name).2 h)]
    have l : Rs.slen (FILE_TEXT (α := α)) + 1 = 17 := by
      show ((String.utf8ByteSize "proj-rs-embedded" : Nat) : Int) + 1 = 17
      rfl
    simp only [l]
    by_cases c : 17 ≤ size
    · have w : Rs.wrapU 64 size = size := Int.emod_eq_of_lt (by omega) (by omega)
      rw [if_pos c, if_pos ⟨by omega, by rw [w]; omega⟩]; rfl
    · rw [if_neg c, if_neg]
      · rfl
      · rintro ⟨a, b⟩
        have w : Rs.wrapU 64 size = size := Int.emod_eq_of_lt a (by omega)
        rw [w] at b; omega
  · intro h
    rw [if_neg (fun c => h ((t4_is_embedded (α := α) name).1 c))]
    show Id.run (match v.default'.full_pathname with | some _ => _ | none => _) = _
    cases v.default'.full_pathname <;> rfl

/-- The other methods are those of the default VFS, given the same arguments and with its answer as it is. For one that it
does not have: 2570 to delete, 3338 to test, no random byte, no sleep, and `SQLITE_ERROR` for the time. -/
theorem t4_forwarded (v : Vfs α) (name : Option String) (n : Int) :
    x_delete v name n = (v.default'.delete.map fun f => f name n).getD 2570
    ∧ x_access v name n = (v.default'.access.map fun f => f name n).getD (3338, 0)
    ∧ x_randomness v n = (v.default'.randomness.map fun f => f n).getD (0, #[])
    ∧ x_sleep v n = (v.default'.sleep.map fun f => f n).getD 0
    ∧ x_current_time v = (v.default'.current_time.map fun f => f ()).getD (1, (0.0 : α)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · unfold x_delete; unfold Gen.projdb_exe.inner; dsimp only; cases v.default'.delete <;> rfl
  · unfold x_access; unfold Gen.projdb_exe.inner; dsimp only; cases v.default'.access <;> rfl
  · unfold x_randomness; unfold Gen.projdb_exe.inner; dsimp only; cases v.default'.randomness <;> rfl
  · unfold x_sleep; unfold Gen.projdb_exe.inner; dsimp only; cases v.default'.sleep <;> rfl
  · unfold x_current_time; unfold Gen.projdb_exe.inner; dsimp only; cases v.default'.current_time <;> rfl

/-- The file is read only and never changes: closing, syncing and locking always succeed, no other process holds a lock,
writing and cutting always fail with their own code, no control operation is known, and the file is declared immutable. -/
theorem t4_io_constants (n : Int) :
    io_ok (α := α) = 0 ∧ io_sync (α := α) n = 0 ∧ io_lock (α := α) n = 0 ∧ io_reserved (α := α) = (0, 0)
    ∧ io_write (α := α) = 778 ∧ io_truncate (α := α) n = 1546 ∧ io_control (α := α) n = 12
    ∧ io_characteristics (α := α) = 8192 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- `xFileSize` gives the length of the database when it fits in 63 bits, else, and without a database, `SQLITE_IOERR_FSTAT`. -/
theorem t4_io_size (p : Gen.projdb_pages.Pages) (h0 : 0 ≤ p.len) :
    io_size (α := α) (some p) = (if p.len < 2 ^ 63 then (0, p.len) else (1802, 0)) ∧ io_size (α := α) none = (1802, 0) := by
  refine ⟨?_, rfl⟩
  unfold io_size
  dsimp only
  rw [show p.len' (α := α) = p.len from rfl]
  by_cases h : p.len < 2 ^ 63
  · rw [ite_eq_left h, ite_eq_left (by omega)]; rfl
  · rw [ite_eq_right h, ite_eq_right (by omega)]; rfl

/-- A connection needs pages that are parsed, the VFS under the name `proj-rs-exe`, a database that opens under the URI and a
cache size that is accepted. When one is missing the answer is `none`, never another database. -/
theorem t4_open (pages : Array Int) (c : Gen.outside.Connection α) :
    open' pages = some c ↔ (Gen.projdb_pages.Pages.parse (α := α) pages).isSome = true
      ∧ Gen.outside.has_vfs (α := α) "proj-rs-exe" = true
      ∧ Gen.outside.Connection.open_with_flags_and_vfs (α := α) "file:proj-rs-embedded?immutable=1&cache=shared" 32833 "proj-rs-exe" = .ok c
      ∧ (c.ask "cache_size" #[]).toOption.isSome = true := by
  have fl : Rs.bitOr (Rs.bitOr (Gen.outside.OpenFlags.SQLITE_OPEN_READ_ONLY (α := α)) (Gen.outside.OpenFlags.SQLITE_OPEN_URI (α := α)))
      (Gen.outside.OpenFlags.SQLITE_OPEN_NO_MUTEX (α := α)) = 32833 := by
    show Rs.bitOr (Rs.bitOr 1 64) 32768 = 32833
    decide
  unfold open'
  simp only [fl]
  cases Gen.projdb_pages.Pages.parse (α := α) pages with
  | none => simp
  | some p =>
    simp only [Option.bind_eq_bind, Option.bind_some, Option.isSome_some, true_and]
    by_cases h : Gen.outside.has_vfs (α := α) "proj-rs-exe" = true
    · rw [if_neg (not_not.2 h)]
      simp only [h, true_and]
      cases Gen.outside.Connection.open_with_flags_and_vfs (α := α) "file:proj-rs-embedded?immutable=1&cache=shared" 32833 "proj-rs-exe" with
      | error e =>
        constructor
        · intro h; cases h
        · rintro ⟨h, -⟩; cases h
      | ok c' =>
        have pr : (Gen.outside.Connection.pragma_update (α := α) c' none "cache_size" "-500").toOption
            = (c'.ask "cache_size" #[]).toOption.map fun _ => () := by
          unfold Gen.outside.Connection.pragma_update Gen.outside.Connection.execute
          cases c'.ask "cache_size" #[] <;> rfl
        show ((Gen.outside.Connection.pragma_update (α := α) c' none "cache_size" "-500").toOption.bind fun _ => some c') = some c ↔ _
        rw [pr]
        cases q : c'.ask "cache_size" #[] with
        | error e =>
          constructor
          · intro h; cases h
          · rintro ⟨h, h2⟩; cases h; rw [q] at h2; cases h2
        | ok r =>
          constructor
          · intro h; cases h; exact ⟨rfl, by rw [q]; rfl⟩
          · rintro ⟨h, -⟩; cases h; rfl
    · rw [if_pos h]
      constructor
      · intro h; cases h
      · rintro ⟨h', -⟩; exact absurd h' h

end ProjModel.T4Vfs
