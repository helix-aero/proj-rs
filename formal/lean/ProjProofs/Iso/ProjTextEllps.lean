import ProjProofs.Reals
import ProjModel.Gen.iso19111.projstring.s02
import ProjModel.Gen.iso19111.projstring.s03

/-! # CRS to PROJ string: what `+ellps`, `+R`, `+a`, `+rf`, `+b` say -/

namespace ProjProofs.ProjTextG6

open ProjModel Gen.iso19111.projstring Gen.iso19111.model

set_option linter.unusedSimpArgs false

/-- `y` is `x` within one part in `1e10`. -/
def Near (x y : ℝ) : Prop := |x - y| < 1e-10 * |y|

/-- The row of PROJ's ellipsoid table named `id` has this semi-major axis, and its second number (inverse
flattening if the flag is set, else the semi-minor axis) is that of the shape given: `inverse` or `minor`,
the missing one derived from the other. -/
def RowMatches (id : String) (major : ℝ) (inverse minor : Option ℝ) : Prop :=
  ∃ name a second isInverse, (id, name, a, second, isInverse) ∈ (Gen.ellipsoid.PJ_ELLPS (α := ℝ)).toList ∧
    ¬ (1e-10 * |a| ≤ |major - a|) ∧
    ((isInverse = true ∧ ∃ rf, (inverse = some rf ∨ ∃ b, minor = some b ∧ b ≠ major ∧ rf = major / (major - b)) ∧
        Near rf second) ∨
      (isInverse = false ∧ ∃ b, (minor = some b ∨ ∃ rf, inverse = some rf ∧ b = major * (1 - 1 / rf)) ∧
        Near b second))

/-- `+ellps=id` is only chosen when the table's `id` is the same ellipsoid to `1e-10` relative: never a
neighbouring one. -/
theorem well_known_ellps_matches (major : ℝ) (inverse minor : Option ℝ) (id : String)
    (h : well_known_ellps major inverse minor = some id) : RowMatches id major inverse minor := by
  unfold well_known_ellps at h
  rw [Option.map_eq_some_iff] at h
  obtain ⟨⟨i, name, a, second, flag⟩, hf, rfl⟩ := h
  unfold well_known_ellps_entry at hf
  dsimp only [] at hf
  have hm := Array.mem_toList_iff.2 (Array.mem_of_find?_eq_some hf)
  have hp := Array.find?_some hf
  dsimp only [Id.run] at hp
  refine ⟨name, a, second, flag, hm, ?_⟩
  split at hp
  · cases hp
  rename_i hmaj
  refine ⟨by norm_num [num_ofScientific] at hmaj ⊢; exact hmaj, ?_⟩
  have inv : ∀ v, inverse.filter (fun value => decide (¬ Num.eq value (0.0 : ℝ))) = some v → inverse = some v := by
    intro v hv
    exact (Option.filter_eq_some_iff.1 hv).1
  cases flag
  · right
    refine ⟨rfl, ?_⟩
    change Option.getD _ false = true at hp
    rcases hmin : minor.or (Option.map (fun value => major * ((1.0 : ℝ) - ((1.0 : ℝ) / value)))
        (inverse.filter (fun value => decide (¬ Num.eq value (0.0 : ℝ))))) with _ | b
    · rw [hmin] at hp
      cases hp
    · simp only [hmin, Option.map_some, Option.getD_some, decide_eq_true_eq] at hp
      refine ⟨b, ?_, by unfold Near; norm_num [num_ofScientific] at hp ⊢; exact hp⟩
      rcases hm' : minor with _ | b'
      · right
        rw [hm', Option.none_or, Option.map_eq_some_iff] at hmin
        obtain ⟨rf, hrf, rfl⟩ := hmin
        exact ⟨rf, inv rf hrf, by norm_num [num_ofScientific]⟩
      · left
        rw [hm', Option.some_or] at hmin
        exact hmin
  · left
    refine ⟨rfl, ?_⟩
    change Option.getD _ false = true at hp
    rcases hinv : (inverse.filter (fun value => decide (¬ Num.eq value (0.0 : ℝ)))).or
        (Option.map (fun b => major / (major - b))
          ((minor.or (Option.map (fun value => major * ((1.0 : ℝ) - ((1.0 : ℝ) / value)))
            (inverse.filter (fun value => decide (¬ Num.eq value (0.0 : ℝ)))))).filter
              (fun b => decide (¬ Num.eq b major)))) with _ | rf
    · rw [hinv] at hp
      cases hp
    · simp only [hinv, Option.map_some, Option.getD_some, decide_eq_true_eq] at hp
      refine ⟨rf, ?_, by unfold Near; norm_num [num_ofScientific] at hp ⊢; exact hp⟩
      rcases hf' : inverse.filter (fun value => decide (¬ Num.eq value (0.0 : ℝ))) with _ | v
      · right
        rw [hf', Option.none_or, Option.map_eq_some_iff] at hinv
        obtain ⟨b, hb, rfl⟩ := hinv
        rw [Option.filter_eq_some_iff] at hb
        obtain ⟨hb1, hb2⟩ := hb
        simp only [hf', Option.map_none, Option.or_none] at hb1
        exact ⟨b, hb1, by simpa using hb2, rfl⟩
      · left
        simp only [hf', Option.some_or, Option.some.injEq] at hinv
        rw [← hinv]
        exact inv v hf'

/-- What a CRS export writes for an ellipsoid, completely: a table name that matches it, or else its own
semi-major axis in metres under `+R` or `+a`, with its own inverse flattening or minor axis. -/
theorem ellipsoid_written (e : Ellipsoid ℝ) :
    let a := e.semi_major_axis.si_value
    let flattening := if e.inverse_flattening' = 0 then none else some e.inverse_flattening'
    let minor := e.semi_minor_axis.map (Measure.si_value (α := ℝ))
    let n := Gen.iso19111.pipeline.proj_number (α := ℝ)
    (∃ id, ellipsoid_params e = #[("ellps", id)] ∧ RowMatches id a flattening minor) ∨
    ellipsoid_params e = #[("R", n a)] ∨
    (e.inverse_flattening' ≠ 0 ∧ e.is_sphere = false ∧
      ellipsoid_params e = #[("a", n a), ("rf", n e.inverse_flattening')]) ∨
    (∃ b, minor = some b ∧ e.is_sphere = false ∧ ellipsoid_params e = #[("a", n a), ("b", n b)]) := by
  intro a flattening minor n
  have hfl : (if (decide (¬ Num.eq e.inverse_flattening' (0.0 : ℝ))) = true then some e.inverse_flattening' else none)
      = flattening := by
    simp only [flattening]
    by_cases h : e.inverse_flattening' = 0
    · rw [if_pos h, if_neg]
      norm_num [h, num_ofScientific]
    · rw [if_neg h, if_pos]
      norm_num [h, num_ofScientific]
  unfold ellipsoid_params
  simp only [hfl]
  change (∃ id, (Id.run _) = #[("ellps", id)] ∧ _) ∨ _
  rcases hw : well_known_ellps a flattening minor with _ | id
  swap
  · left
    refine ⟨id, ?_, well_known_ellps_matches _ _ _ _ hw⟩
    simp only [a, minor] at hw
    simp only [hw, Id.run]
    rfl
  right
  simp only [a, minor] at hw
  simp only [hw, Id.run, pure_bind]
  rcases hs : e.is_sphere
  swap
  · left
    rfl
  simp only [Bool.false_eq_true, if_false]
  rcases hf : flattening with _ | inv
  · rcases hm : minor with _ | b
    · left
      simp only [minor] at hm
      simp only [hm]
      rfl
    · right; right
      refine ⟨b, rfl, trivial, ?_⟩
      simp only [minor] at hm
      simp only [hm]
      rfl
  · have hinv : e.inverse_flattening' ≠ 0 ∧ inv = e.inverse_flattening' := by
      simp only [flattening] at hf
      split at hf
      · cases hf
      · rename_i h
        exact ⟨h, (Option.some.inj hf).symm⟩
    rcases hd : e.declared_inverse_flattening with _ | d
    · rcases hm : minor with _ | b
      · left
        simp only [minor] at hm
        simp only [hm]
        rfl
      · right; right
        refine ⟨b, rfl, trivial, ?_⟩
        simp only [minor] at hm
        simp only [hm]
        rfl
    · right; left
      refine ⟨hinv.1, trivial, ?_⟩
      rw [hinv.2]
      rfl

end ProjProofs.ProjTextG6
