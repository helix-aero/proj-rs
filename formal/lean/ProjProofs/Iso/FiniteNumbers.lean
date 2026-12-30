import ProjProofs.LemmasC
import ProjModel.Gen.iso19111.wkt_import.s01

/-! # A number read in a WKT is finite -/

namespace ProjModel.FiniteNumbers

open ProjModel Gen.iso19111 Gen.iso19111.wkt_import

variable {α : Type} [Num α]

/-- Whatever a node holds, the number read in it is finite, and a text that starts with a quote is no number. -/
theorem as_f64_finite (n : WktNode) (x : α) (h : as_f64 (α := α) n = .ok x) :
    Num.isFinite x = true ∧ Rs.startsWith (Rs.trim n.value) (Rs.pChar '"') = false := by
  unfold as_f64 at h
  dsimp only at h
  split at h
  · cases h
  · rename_i c
    rw [not_or] at c
    refine ⟨?_, by simpa using c.2⟩
    cases e : (Rs.parseF (Rs.trim n.value) : Except Unit α).toOption.filter (fun number => Num.isFinite number) with
    | none => rw [e] at h; cases h
    | some y =>
      rw [e] at h
      cases h
      exact (Option.filter_eq_some_iff.1 e).2

end ProjModel.FiniteNumbers
