import ProjProofs.LemmasC
import ProjModel.Gen.projdb.s01

/-! # `projdb`: the connection to the database, and the errors it answers -/

namespace ProjModel.Gen.projdb.M2

open Gen.projdb

variable {α : Type} [Num α]

/-- The text of an error is added after what the formatter holds: the message itself for a database that does not open, the
text of SQLite otherwise. Writing it never fails. -/
theorem fmt_appends (e : DbFail) (f : String) :
    e.fmt (α := α) f = .ok (f ++ match e with
      | .Open m => m
      | .Sql s => Gen.outside.SqlError.to_string (α := α) s) := by
  cases e <;> rfl

/-- What a query answers goes through `with_db`, and its error too, marked as an error of SQLite: none is lost and none is
turned into an answer. -/
theorem with_db_spec {T : Type} [Inhabited T] (body : Gen.outside.Connection α → Except Gen.outside.SqlError T) :
    (∀ v, with_db body = .ok v ↔ body (Gen.outside.embedded (α := α)) = .ok v)
      ∧ ∀ e, with_db body = .error e ↔ ∃ s, body (Gen.outside.embedded (α := α)) = .error s ∧ e = .Sql s := by
  unfold with_db
  cases body (Gen.outside.embedded (α := α)) with
  | ok v => exact ⟨fun w => by simp [Except.mapError], fun e => by simp [Except.mapError]⟩
  | error s => exact ⟨fun w => by simp [Except.mapError], fun e => by simp [Except.mapError, eq_comm]⟩

/-- With auxiliary databases or without, the connection of the model is the embedded database. -/
theorem open_lazy_or_copy_embedded : open_lazy_or_copy (α := α) = .ok (Gen.outside.embedded (α := α)) := by
  unfold open_lazy_or_copy
  split_ifs <;> rfl

/-- `with_aux` gives back the connection it was called on, and only once the auxiliary databases are attached. -/
theorem with_aux_ok (c r : Gen.outside.Connection α) : with_aux c = .ok r ↔ r = c ∧ attach_aux c = .ok () := by
  unfold with_aux
  cases h : attach_aux c with
  | error e => simp only [LotC.except_bind_error]; constructor <;> intro k
               · cases k
               · cases k.2
  | ok u => simp only [LotC.except_bind_ok]; constructor
            · intro k; cases k; simp
            · rintro ⟨rfl, _⟩; rfl

end ProjModel.Gen.projdb.M2
