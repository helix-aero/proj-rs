import ProjProofs.Reals
import ProjModel.Gen.projdb.s01
import ProjModel.Gen.projdb.s03

/-! # The connections to the embedded database: what a session keeps, as the source writes it -/

set_option linter.unusedSectionVars false

namespace ProjModel.U6Session

open Gen.projdb Gen.outside

variable {α : Type} [Num α]

/-- With the lists of the thread at their first value: the start of a session is depth 1. A read then gives nothing to keep, a session being closed, whatever `PROJ_AUX_DB` says. The end taken alone,
which the program never does, leaves 2^64 - 1, one less than zero on 64 bits. The connection of the session comes from the stand-in `shared_read_only`, which has none. -/
theorem u6_session (connection : Connection α) (guard : SessionGuard) :
    session_written (α := α) = ⟨1, none, #[]⟩ ∧ give_back_written connection = ⟨0, none, #[]⟩ ∧ (guard.drop_written (α := α)).1 = ⟨2 ^ 64 - 1, none, #[]⟩ := by
  refine ⟨rfl, ?_, rfl⟩
  unfold give_back_written
  dsimp only
  split <;> rfl

/-- By definition: a connection keeps 64 compiled statements, and is the same one. -/
theorem u6_keep_statements (connection : Connection α) : keep_statements_written connection = (connection, 64) := rfl

/-- The shared connection. With `PROJ_AUX_DB` there is none, and nothing is kept. Without it, and no connection held yet, it is the read-only image, which the thread then keeps:
the answer and what is kept are the same. The stand-in, which always has none, agrees exactly when `PROJ_AUX_DB` is set. -/
theorem u6_shared (h : (var_os (α := α) "PROJ_AUX_DB").isSome = true) :
    shared_read_only_written (α := α) = .ok (none, none) ∧ Except.map Prod.fst (shared_read_only_written (α := α)) = shared_read_only (α := α) := by
  have : shared_read_only_written (α := α) = .ok (none, none) := by
    unfold shared_read_only_written
    dsimp only
    rw [ite_eq_left h]
    rfl
  exact ⟨this, by rw [this]; rfl⟩

theorem u6_shared_image (h : var_os (α := α) "PROJ_AUX_DB" = none) :
    shared_read_only_written (α := α) = (match read_only_image (α := α) with
      | .ok image => .ok (some image, some image)
      | .error e => .error (.Open (SqlError.to_string (α := α) e))) := by
  unfold shared_read_only_written
  dsimp only
  rw [h]
  rfl

/-- The read-only image. When the file system of the program opens the pages, it is that connection. When it does not, the whole image is decompressed into a base in memory, and the two errors
are those of the pages and of the setting, which asks for a map of 2^30 bytes. What SQLite answers is a value of the outside. -/
theorem u6_read_only_image :
    (∀ c, Gen.projdb_exe.open' (α := α) (PROJ_PAGES (α := α)) = some c → read_only_image_written (α := α) = .ok c) ∧
      (Gen.projdb_exe.open' (α := α) (PROJ_PAGES (α := α)) = none → ∀ r, read_only_image_written (α := α) = .ok r ↔
        deserialize_embedded (database (α := α) ":memory:") "main" = .ok r ∧ r.pragma_update none "mmap_size" (toString (MMAP_SIZE (α := α))) = .ok ()) := by
  have size : toString (MMAP_SIZE (α := α)) = "1073741824" := by
    unfold MMAP_SIZE Rs.shl
    rw [show (1 : ℤ) * 2 ^ (30 : ℤ).toNat = 1073741824 from by norm_num]
    decide
  rw [size]
  constructor
  · intro c h
    unfold read_only_image_written
    rw [h]
    rfl
  · intro h r
    unfold read_only_image_written
    rw [h]
    dsimp only [Connection.open_in_memory, bind, Except.bind, pure, Except.pure]
    cases deserialize_embedded (database (α := α) ":memory:") "main" with
    | error e => simp
    | ok c =>
      dsimp only
      cases hp : c.pragma_update none "mmap_size" "1073741824" with
      | error e =>
        simp only [reduceCtorEq, false_iff, not_and, Except.ok.injEq]
        rintro rfl; rw [hp]; simp
      | ok u =>
        simp only [Except.ok.injEq]
        constructor
        · rintro rfl; exact ⟨rfl, hp⟩
        · exact fun x => x.1

end ProjModel.U6Session
