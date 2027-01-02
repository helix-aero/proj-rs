import ProjProofs.LemmasC
import ProjModel.Gen.projections.models.tinshift.s01
import ProjModel.Gen.projections.models.tinshift.s02

/-! # `models/tinshift`: rows and geometry blobs of a GeoPackage -/

set_option linter.unusedSimpArgs false
set_option linter.deprecated false
set_option linter.unusedTactic false
set_option linter.unusedVariables false

namespace ProjModel.Gen.projections.models.tinshift

open LotC

/-- A vertex id that is found gives the index of a row with that id. -/
theorem lookup_fid_ok (map : Array (ℤ × ℤ)) (fid index : ℤ) (h : lookup_fid (α := ℝ) map fid = .ok index) :
    (fid, index) ∈ map := by
  unfold lookup_fid at h
  cases hf : map.find? (fun x => decide (x.1 = fid)) with
  | none => simp [hf, Rs.okOr] at h
  | some p =>
    simp only [hf, Rs.okOr, Option.map_some, Except.ok.injEq] at h
    have m := Array.mem_of_find?_eq_some hf
    have k := Array.find?_some hf
    obtain ⟨a, b⟩ := p
    simp only [decide_eq_true_eq] at k h
    subst k h
    exact m

/-- A vertex id is refused only when no row has it. -/
theorem lookup_fid_error (map : Array (ℤ × ℤ)) (fid : ℤ) (e : Gen.engine.CreateError)
    (h : lookup_fid (α := ℝ) map fid = .error e) : e = .IllegalValue "file" ∧ ∀ index, (fid, index) ∉ map := by
  unfold lookup_fid at h
  cases hf : map.find? (fun x => decide (x.1 = fid)) with
  | some p => simp [hf, Rs.okOr] at h
  | none =>
    simp only [hf, Rs.okOr, Option.map_none, Except.error.injEq] at h
    refine ⟨h.symm, fun index hm => ?_⟩
    have := Array.find?_eq_none.mp hf _ hm
    simp at this

/-- A geometry blob shorter than a header, or not starting with `GP`, gives no point. -/
theorem gpkg_xy_refuses (blob : Array ℤ) (h : (blob.size : ℤ) < 8 ∨ Rs.idx blob 0 ≠ 71 ∨ Rs.idx blob 1 ≠ 80) :
    gpkg_xy (α := ℝ) blob = none := by
  have c : (((Int.ofNat blob.size) < (8 : ℤ)) ∨ ((Rs.idx blob 0) ≠ 71)) ∨ ((Rs.idx blob 1) ≠ 80) := by
    rcases h with h | h | h
    · exact .inl (.inl h)
    · exact .inl (.inr h)
    · exact .inr h
  unfold gpkg_xy
  rw [ite_eq_left c]

end ProjModel.Gen.projections.models.tinshift
