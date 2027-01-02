import ProjProofs.Reals
import ProjModel.Gen.iso19111.json_read.s00
import ProjModel.Gen.iso19111.json_read.s01

/-! # The usage of a PROJJSON object: scope, area, bounding box, vertical and temporal extents; units -/

namespace ProjModel.M3JsonDomain

open ProjModel Gen.iso19111.json_read Gen.iso19111.model

local notation "Obj" => Gen.crs_text.Object

variable {α : Type} [Num α]

theorem contains_false (o : Obj α) (k : String) (h : ¬ contains o k = true) : o.get k = none := by
  unfold contains at h
  cases h2 : o.get k with
  | none => rfl
  | some v => simp [h2] at h

/-- A vertical extent has its two bounds as numbers; its unit is the one written, or the metre when none is. -/
theorem m3_vertical_extent (o : Obj α) (e : VerticalExtent α) (h : Reader.build_vertical_extent o = .ok (some e)) :
    ∃ x, get_object o "vertical_extent" = .ok x ∧ get_number x "minimum" = .ok e.minimum ∧
      get_number x "maximum" = .ok e.maximum ∧
      ((x.get "unit" = none ∧ e.unit = UnitOfMeasure.metre) ∨ get_unit x "unit" = .ok e.unit) := by
  unfold Reader.build_vertical_extent at h
  simp only [bind, Except.bind, pure, Except.pure] at h
  repeat' split at h
  all_goals try cases h
  all_goals
    refine ⟨_, by assumption, by assumption, by assumption, ?_⟩
  · exact .inr (by assumption)
  · exact .inl ⟨contains_false _ _ (by assumption), rfl⟩

/-- It is absent exactly when its key is. -/
theorem m3_vertical_extent_none (o : Obj α) :
    Reader.build_vertical_extent o = .ok none ↔ o.get "vertical_extent" = none := by
  constructor
  · intro h
    unfold Reader.build_vertical_extent at h
    simp only [bind, Except.bind, pure, Except.pure] at h
    split at h
    · exact contains_false _ _ (by assumption)
    · repeat' split at h
      all_goals cases h
  · intro h
    unfold Reader.build_vertical_extent contains
    simp [h, pure, Except.pure]

theorem box_ok (s w n e : ℝ) (h : ¬ (((((¬ ((decide ((-90.0 : ℝ) ≤ s) && decide (s ≤ (90.0 : ℝ))) = true)) ∨
    (¬ ((decide ((-90.0 : ℝ) ≤ n) && decide (n ≤ (90.0 : ℝ))) = true))) ∨ (s > n)) ∨
    (¬ ((decide ((-180.0 : ℝ) ≤ w) && decide (w ≤ (180.0 : ℝ))) = true))) ∨
    (¬ ((decide ((-180.0 : ℝ) ≤ e) && decide (e ≤ (180.0 : ℝ))) = true)))) :
    -90 ≤ s ∧ s ≤ n ∧ n ≤ 90 ∧ -180 ≤ w ∧ w ≤ 180 ∧ -180 ≤ e ∧ e ≤ 180 := by
  simp only [not_or, not_not, Bool.and_eq_true, decide_eq_true_eq, not_lt, gt_iff_lt] at h
  norm_num at h
  exact ⟨h.1.1.1.1.1, h.1.1.2, h.1.1.1.2.2, h.1.2.1, h.1.2.2, h.2.1, h.2.2⟩

/-- The box of a usage that is read lies on the globe, south not above north; the four sides are there together or
not at all. West may be greater than east: the box then crosses the antimeridian. -/
theorem m3_domain_box (o : Obj ℝ) (d : ObjectDomain ℝ) (h : Reader.build_domain o = .ok (some d)) :
    (o.get "bbox" = none ∧ d.south = none ∧ d.west = none ∧ d.north = none ∧ d.east = none) ∨
    ∃ s w n e, d.south = some s ∧ d.west = some w ∧ d.north = some n ∧ d.east = some e ∧
      -90 ≤ s ∧ s ≤ n ∧ n ≤ 90 ∧ -180 ≤ w ∧ w ≤ 180 ∧ -180 ≤ e ∧ e ≤ 180 := by
  by_cases hb : contains o "bbox" = true
  · right
    unfold Reader.build_domain at h
    simp only [bind, Except.bind, pure, Except.pure, hb, ite_true] at h
    cases h1 : get_object o "bbox" with
    | error e => simp only [h1] at h; repeat' split at h
                 all_goals cases h
    | ok b =>
    cases h2 : get_number b "south_latitude" with
    | error e => simp only [h1, h2] at h; repeat' split at h
                 all_goals cases h
    | ok s =>
    cases h3 : get_number b "west_longitude" with
    | error e => simp only [h1, h2, h3] at h; repeat' split at h
                 all_goals cases h
    | ok w =>
    cases h4 : get_number b "north_latitude" with
    | error e => simp only [h1, h2, h3, h4] at h; repeat' split at h
                 all_goals cases h
    | ok n =>
    cases h5 : get_number b "east_longitude" with
    | error e => simp only [h1, h2, h3, h4, h5] at h; repeat' split at h
                 all_goals cases h
    | ok e =>
    simp only [h1, h2, h3, h4, h5] at h
    repeat' split at h
    all_goals try cases h
    all_goals exact ⟨s, w, n, e, rfl, rfl, rfl, rfl, box_ok s w n e (by assumption)⟩
  · left
    refine ⟨contains_false o _ hb, ?_⟩
    unfold Reader.build_domain at h
    simp only [bind, Except.bind, pure, Except.pure, hb] at h
    repeat' split at h
    all_goals try cases h
    all_goals first | contradiction | exact ⟨rfl, rfl, rfl, rfl⟩

/-- A usage is absent exactly when none of its five members is there. -/
theorem m3_domain_none (o : Obj α) : Reader.build_domain o = .ok none ↔
    o.get "scope" = none ∧ o.get "area" = none ∧ o.get "bbox" = none ∧ o.get "vertical_extent" = none
      ∧ o.get "temporal_extent" = none := by
  constructor
  · intro h
    unfold Reader.build_domain at h
    simp only [bind, Except.bind, pure, Except.pure] at h
    repeat' split at h
    all_goals try cases h
    all_goals
      have c := by assumption
      simp only [Option.isNone_some, Option.isNone_none, Bool.false_eq_true, false_and, and_false, true_and, and_true,
        Option.isNone_iff_eq_none] at c
    subst c
    exact ⟨contains_false _ _ (by assumption), contains_false _ _ (by assumption), contains_false _ _ (by assumption),
      (m3_vertical_extent_none o).1 (by assumption), contains_false _ _ (by assumption)⟩
  · rintro ⟨h1, h2, h3, h4, h5⟩
    unfold Reader.build_domain
    rw [(m3_vertical_extent_none o).2 h4]
    simp [contains, h1, h2, h3, h5, bind, Except.bind, pure, Except.pure]

/-- The unit names that need no factor, and the refusal of any other bare name. -/
theorem m3_get_unit_name (o : Obj α) (k n : String) (u : UnitOfMeasure α) (h : o.get k = some (.String n)) :
    get_unit o k = .ok u ↔ (n = "metre" ∧ u = UnitOfMeasure.metre) ∨ (n = "degree" ∧ u = UnitOfMeasure.degree) ∨
      (n = "unity" ∧ u = UnitOfMeasure.unity.with_identifier "EPSG" "9201") := by
  have hv : get_value o k = .ok (.String n) := by unfold get_value; simp [h]
  unfold get_unit invalid
  simp only [hv, bind, Except.bind, pure, Except.pure]
  split
  · simp [eq_comm]
  · simp [eq_comm]
  · simp [eq_comm]
  · rename_i h1 h2 h3
    constructor
    · intro h; cases h
    · rintro (⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩)
      · exact (h1 h).elim
      · exact (h2 h).elim
      · exact (h3 h).elim

/-- A unit written as an object keeps its name and its factor, whatever its type; the name must be a text and the
factor a number. -/
theorem m3_get_unit_object (o x : Obj α) (k : String) (u : UnitOfMeasure α) (h : o.get k = some (.Object x))
    (hu : get_unit o k = .ok u) : get_string x "name" = .ok u.name ∧ get_number x "conversion_factor" = .ok u.factor := by
  have hv : get_value o k = .ok (.Object x) := by unfold get_value; simp [h]
  unfold get_unit invalid at hu
  simp only [hv, bind, Except.bind, pure, Except.pure] at hu
  repeat' split at hu
  all_goals try cases hu
  all_goals exact ⟨by assumption, by assumption⟩

end ProjModel.M3JsonDomain
