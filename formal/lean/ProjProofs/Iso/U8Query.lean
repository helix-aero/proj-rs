import ProjProofs.Iso.Q1Official

/-! # A question to the database: rows kept by a search, or read one by one -/

namespace ProjModel.U8Query

open ProjModel LotC Gen.iso19111.factory

variable {α : Type} [Num α]

/-- Every answer to a question. Either the search under way kept the rows of this very question, and they are the answer; or it kept none, and the
answer is read from the database: one row for each row of the engine, in its order, up to the cap on the rounds of a loop, each with as many cells as
it has columns and each cell read; so a cell that cannot be read is a refusal, never a cell left out. -/
theorem u8_query_written (db : DatabaseContext α) (sql : String) (params : Array String) (out : Array (Array (Cell α)))
    (h : db.query_written sql params = .ok out) :
    db.conn.search.rows sql params = some out ∨
    (db.conn.search.rows sql params = none ∧
      ∃ raw : Array (Gen.outside.Row α), (Gen.outside.embedded (α := α)).ask sql (params.map fun x => .Text (Rs.bytes x)) = .ok raw ∧
        (out.size = raw.size ∨ out.size = Rs.loopFuel) ∧
        List.Forall₂ (fun (w : Gen.outside.Row α) (row : Array (Cell α)) => row.size = w.cells.size ∧
          ∀ i : ℕ, ∀ hi : i < row.size, Cell.read w i = .ok row[i]) (raw.toList.take out.size) out.toList) := by
  cases k : db.conn.search.rows sql params with
  | some rows =>
    have : db.query_written sql params = .ok rows := by unfold DatabaseContext.query_written; rw [k]; rfl
    rw [this] at h; cases h; exact Or.inl rfl
  | none =>
    have : db.query_written sql params = db.query sql params := by unfold DatabaseContext.query_written; rw [k]; rfl
    rw [this] at h
    exact Or.inr ⟨rfl, Q1Official.q1_query db sql params out h⟩

end ProjModel.U8Query
