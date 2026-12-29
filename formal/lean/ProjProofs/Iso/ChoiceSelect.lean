import ProjProofs.LemmasC
import ProjModel.Gen.iso19111.select.s16

/-! # `iso19111::select`: which candidate may go before which, and which are dropped -/

set_option linter.unusedSimpArgs false

namespace ProjModel.Gen.iso19111.select

open LotC

/-- The six tests `precedes` makes first, all equal. -/
structure SameFlags (a b : Characteristics ℝ) : Prop where
  exportable : a.exportable = b.exportable
  approx : a.approx = b.approx
  ballpark_vertical : a.ballpark_vertical = b.ballpark_vertical
  null : a.null = b.null
  grids_available : a.grids_available = b.grids_available
  grids_known : a.grids_known = b.grids_known

/-- An operation that can be written as a PROJ string always goes before one that cannot. -/
theorem precedes_exportable (a b : Characteristics ℝ) (ha : a.exportable = true) (hb : b.exportable = false) :
    precedes a b = true ∧ precedes b a = false := by
  constructor <;> (unfold precedes; simp [ha, hb])

/-- At equal exportability, an approximate (ballpark) operation never goes before one that is not. -/
theorem precedes_approx (a b : Characteristics ℝ) (he : a.exportable = b.exportable) (ha : a.approx = false)
    (hb : b.approx = true) : precedes a b = true ∧ precedes b a = false := by
  constructor <;> (unfold precedes; simp [he, ha, hb])

/-- Then a ballpark vertical transformation goes after an operation without one. -/
theorem precedes_ballpark_vertical (a b : Characteristics ℝ) (he : a.exportable = b.exportable) (hx : a.approx = b.approx)
    (ha : a.ballpark_vertical = false) (hb : b.ballpark_vertical = true) : precedes a b = true ∧ precedes b a = false := by
  constructor <;> (unfold precedes; simp [he, hx, ha, hb])

/-- Then a null offset goes after a real transformation. -/
theorem precedes_null (a b : Characteristics ℝ) (he : a.exportable = b.exportable) (hx : a.approx = b.approx)
    (hv : a.ballpark_vertical = b.ballpark_vertical) (ha : a.null = false) (hb : b.null = true) :
    precedes a b = true ∧ precedes b a = false := by
  constructor <;> (unfold precedes; simp [he, hx, hv, ha, hb])

/-- Then an operation with a missing grid goes after one whose grids are there. -/
theorem precedes_grids_available (a b : Characteristics ℝ) (he : a.exportable = b.exportable) (hx : a.approx = b.approx)
    (hv : a.ballpark_vertical = b.ballpark_vertical) (hn : a.null = b.null) (ha : a.grids_available = true)
    (hb : b.grids_available = false) : precedes a b = true ∧ precedes b a = false := by
  constructor <;> (unfold precedes; simp [he, hx, hv, hn, ha, hb])

/-- Among candidates with the same six first tests, one of unknown accuracy never goes before one of known accuracy,
whatever their areas and names. -/
theorem precedes_known_accuracy (a b : Characteristics ℝ) (h : SameFlags a b) (ha : 0 ≤ a.accuracy) (hb : b.accuracy < 0) :
    precedes a b = true ∧ precedes b a = false := by
  have hb' : ¬ 0 ≤ b.accuracy := not_le.mpr hb
  constructor <;> (unfold precedes; simp [h.exportable, h.approx, h.ballpark_vertical, h.null, h.grids_available,
    h.grids_known, ha, hb', zero_lit])

/-- With the same six first tests and the same knowledge of the accuracy, the larger area of use goes first, however
accurate the smaller one is. -/
theorem precedes_area (a b : Characteristics ℝ) (h : SameFlags a b) (ha : 0 ≤ a.accuracy) (hb : 0 ≤ b.accuracy)
    (p : 0 < a.area) (q : b.area < a.area) : precedes a b = true ∧ precedes b a = false := by
  have ha' : ¬ a.accuracy < 0 := not_lt.mpr ha
  have hb' : ¬ b.accuracy < 0 := not_lt.mpr hb
  have q' : ¬ a.area < b.area := not_lt.mpr q.le
  constructor
  · unfold precedes
    simp [h.exportable, h.approx, h.ballpark_vertical, h.null, h.grids_available, h.grids_known, ha, hb, ha', hb', zero_lit, p, q]
  · unfold precedes
    by_cases r : 0 < b.area <;>
      simp [h.exportable, h.approx, h.ballpark_vertical, h.null, h.grids_available, h.grids_known, ha, hb, ha', hb', zero_lit, p, q, q', r]

/-- At equal positive areas and known accuracies, the more accurate goes first. -/
theorem precedes_more_accurate (a b : Characteristics ℝ) (h : SameFlags a b) (ha : 0 ≤ a.accuracy) (q : a.accuracy < b.accuracy)
    (p : 0 < a.area) (e : b.area = a.area) : precedes a b = true ∧ precedes b a = false := by
  have hb : 0 ≤ b.accuracy := le_trans ha q.le
  have ha' : ¬ a.accuracy < 0 := not_lt.mpr ha
  have hb' : ¬ b.accuracy < 0 := not_lt.mpr hb
  have q' : ¬ b.accuracy < a.accuracy := not_lt.mpr q.le
  constructor <;> (unfold precedes; simp [h.exportable, h.approx, h.ballpark_vertical, h.null, h.grids_available,
    h.grids_known, ha, hb, ha', hb', zero_lit, p, q, q', e])

/-- DISCARD keeps exactly the candidates whose grids are available, in their order. -/
theorem discard_missing_spec (l : Array (Gen.iso19111.model.CoordinateOperation ℝ × Characteristics ℝ)) :
    (discard_missing l).toList.Sublist l.toList ∧
      ∀ p, p ∈ discard_missing l ↔ p ∈ l ∧ p.2.grids_available = true := by
  unfold discard_missing
  constructor
  · rw [Array.toList_filter]; exact List.filter_sublist
  · rintro ⟨a, b⟩
    simp [Array.mem_filter]

/-- A candidate the filter keeps under an asked accuracy (not 0) has an accuracy, as `get_accuracy` reads it, that is
known and within it; and when ballpark is forbidden it has no ballpark transformation. -/
theorem keeps_spec (f : CandidateFilter ℝ) (op : Gen.iso19111.model.CoordinateOperation ℝ) (h : f.keeps op = true) :
    (∀ limit, f.accuracy = some limit → limit ≠ 0 →
      0 ≤ Gen.iso19111.compound.get_accuracy op ∧ Gen.iso19111.compound.get_accuracy op ≤ limit) ∧
    (f.ballpark = .Forbidden → op.has_ballpark_transformation = false) := by
  have eqn : ∀ a b : ℝ, Num.eq a b ↔ a = b := fun _ _ => Iff.rfl
  unfold CandidateFilter.keeps at h
  constructor
  · intro limit hl h0
    have e : f.accuracy.filter (fun (limit : ℝ) => decide (¬ Num.eq limit (0.0 : ℝ))) = some limit := by
      rw [hl]; simp [eqn, zero_lit, h0]
    rw [e] at h
    by_cases c : Gen.iso19111.compound.get_accuracy op < (0.0 : ℝ) ∨ Gen.iso19111.compound.get_accuracy op > limit
    · simp only [c, if_true, id_run, id_pure] at h
      cases h
    · push_neg at c
      exact ⟨by simpa [zero_lit] using c.1, by simpa using c.2⟩
  · intro hb
    rw [hb] at h
    generalize f.accuracy.filter (fun (limit : ℝ) => decide (¬ Num.eq limit (0.0 : ℝ))) = o at h
    cases o with
    | none => simpa using h
    | some limit =>
      by_cases c : Gen.iso19111.compound.get_accuracy op < (0.0 : ℝ) ∨ Gen.iso19111.compound.get_accuracy op > limit
      · simp only [c, if_true, id_run, id_pure] at h
        cases h
      · simp only [c, if_false, id_run, id_pure] at h
        simpa using h

end ProjModel.Gen.iso19111.select
