import ProjProofs.Core.M6Chunks
import ProjModel.Gen.network.s00
import ProjModel.Gen.network_builtin
import ProjModel.Gen.projdb.s00

/-! # What small functions leave in the thread or behind a lock -/

namespace ProjModel.V1States

variable {α : Type} [Num α]

/-- The thread remembers that a file is not on the server exactly for the statuses 404 and 410; no reply at all is not one of them. -/
theorem v1_record_status (status : Option ℤ) :
    Gen.network.record_status (α := α) status = true ↔ status = some 404 ∨ status = some 410 := by
  unfold Gen.network.record_status
  split <;> simp_all

/-- The flag of the shared connection is up while the guard lives, and down after it. -/
theorem v1_held : (Gen.projdb.Held.set (α := α)).2 = true ∧ Gen.projdb.Held.drop (α := α) (Gen.projdb.Held.set (α := α)).1 = false := ⟨rfl, rfl⟩

/-- A file that is closed is no longer in the table, and the other files stay as they were. -/
theorem v1_close (h : Gen.network_builtin.BuiltinHttp) (handle : Gen.network.NetworkHandle) (k : ℤ) :
    Rs.mapGet (Gen.network_builtin.BuiltinHttp.close_written (α := α) h handle) k =
      if k = handle.f0 then none else Rs.mapGet (Gen.network_builtin.BuiltinHttp.table (α := α) h) k :=
  M6Chunks.get_del _ _ _

end ProjModel.V1States
