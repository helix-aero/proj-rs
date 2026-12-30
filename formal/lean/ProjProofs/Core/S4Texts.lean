import ProjModel.Gen.dms
import ProjModel.Gen.projsync

/-! # Small functions of `src/dms.rs` and `src/projsync.rs` -/

namespace ProjModel.S4Texts

open ProjModel

variable {α : Type} [Num α]

/-- The seconds as C writes them: a NaN is `nan` or `-nan` by the sign it carries, whatever the decimals asked for; any other
number has the decimals asked for. -/
theorem s4_c_fixed (v : α) (d : Int) :
    (Num.isNan v = true → Num.isSignNegative v = true → Gen.dms.c_fixed v d = "-nan") ∧
    (Num.isNan v = true → Num.isSignNegative v = false → Gen.dms.c_fixed v d = "nan") ∧
    (Num.isNan v = false → Gen.dms.c_fixed v d = Num.fixed d.toNat v) := by
  unfold Gen.dms.c_fixed
  refine ⟨fun h k => ?_, fun h k => ?_, fun h => ?_⟩ <;> simp_all

/-- The address of a failed download comes back, and the message is a fixed text and that address: two failures have one message
exactly when they have one address. -/
theorem s4_download_error (u f : String) (e e' : Gen.projsync.DownloadError) :
    (Gen.projsync.DownloadError.mk u).url' (α := α) = u ∧
    e.fmt (α := α) f = .ok (f ++ ("cannot download " ++ e.url' (α := α))) ∧
    (e.fmt (α := α) f = e'.fmt (α := α) f ↔ e.url' (α := α) = e'.url' (α := α)) := by
  have k : ∀ e : Gen.projsync.DownloadError, e.fmt (α := α) f = .ok (f ++ ("cannot download " ++ e.url' (α := α))) := fun _ => rfl
  refine ⟨rfl, k e, ?_⟩
  rw [k, k]
  constructor
  · intro h
    have h := congrArg String.toList (Except.ok.inj h)
    simp only [String.toList_append, List.append_cancel_left_eq] at h
    exact String.toList_injective h
  · intro h; rw [h]

/-- The entries put in an index come back, in their order; two indexes compare equal exactly when they have as many entries and
the entries at the same place compare equal. -/
theorem s4_index_entries (l : Array (Gen.projsync.Entry α)) (a b : Gen.projsync.Index α) :
    (Gen.projsync.Index.mk l).entries' = l ∧
    (a.beq b = true ↔ a.entries'.size = b.entries'.size ∧
      ∀ x ∈ a.entries'.zip b.entries', Gen.projsync.Entry.beq x.1 x.2 = true) := by
  refine ⟨rfl, ?_⟩
  unfold Gen.projsync.Index.beq Gen.projsync.Index.entries'
  rw [Bool.and_eq_true, beq_iff_eq, Array.all_eq_true']

end ProjModel.S4Texts
