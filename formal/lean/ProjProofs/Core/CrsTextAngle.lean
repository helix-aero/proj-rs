import ProjProofs.Reals
import ProjModel.Gen.crs.s00
import ProjModel.Gen.crs.s01

/-! # Angles and units read from `proj.db`: EPSG sexagesimal DMS, unit factors, axis order -/

namespace ProjProofs.CrsTextG6

open ProjModel Gen.crs

set_option linter.unusedSimpArgs false

/-- The reading of a non negative EPSG:9110 value `d + m/100 + s/10000`. -/
private theorem sexagesimal_abs (d m : ℕ) (s : ℝ) (hm : m < 60) (hs0 : 0 ≤ s) (hs : s < 60) :
    (⌊(d : ℝ) + m / 100 + s / 10000⌋ = (d : ℤ)) ∧
    ⌊((d : ℝ) + m / 100 + s / 10000 - d) * 100 + 1e-8⌋ = (m : ℤ) := by
  have hm' : (m : ℝ) ≤ 59 := by exact_mod_cast Nat.le_of_lt_succ hm
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  constructor
  · rw [Int.floor_eq_iff]
    push_cast
    constructor <;> linarith
  · rw [Int.floor_eq_iff]
    push_cast
    constructor <;> norm_num <;> linarith

/-- Round trip with the EPSG:9110 writing `DDD.MMSSsss`: degrees `d`, minutes `m < 60` and seconds `s < 60`
written as one real are read back as `d + m/60 + s/3600`. -/
theorem sexagesimal_reads_dms (d m : ℕ) (s : ℝ) (hm : m < 60) (hs0 : 0 ≤ s) (hs : s < 60) :
    Gen.crs.sexagesimal_to_degrees ((d : ℝ) + m / 100 + s / 10000)
      = .ok ((d : ℝ) + m / 60 + s / 3600) := by
  have hv : (0 : ℝ) ≤ (d : ℝ) + m / 100 + s / 10000 := by positivity
  obtain ⟨h1, h2⟩ := sexagesimal_abs d m s hm hs0 hs
  have hsec : (((d : ℝ) + m / 100 + s / 10000 - d) * 100 - m) * 100 = s := by ring
  have hm' : (m : ℝ) < 60 := by exact_mod_cast hm
  unfold Gen.crs.sexagesimal_to_degrees
  have hn : ¬ ((d : ℝ) + m / 100 + s / 10000 < 0) := not_lt.2 hv
  simp only [show Num.isSignNegative ((d : ℝ) + m / 100 + s / 10000) = false from decide_eq_false hn,
    Bool.false_eq_true, if_false, num_abs, abs_of_nonneg hv, num_floor, h1]
  norm_num only [num_ofScientific, Int.cast_natCast] at h2 ⊢
  simp only [h2, Int.cast_natCast, hsec]
  rw [if_neg (not_lt.2 hs0)]
  rw [if_neg]
  · simp [pure, Except.pure, bind, Except.bind]
  · rintro (h | h)
    · linarith
    · linarith

/-- The same for a southern or western value: the sign goes over the whole angle, not over the degrees only. -/
theorem sexagesimal_reads_negative_dms (d m : ℕ) (s : ℝ) (hm : m < 60) (hs0 : 0 ≤ s) (hs : s < 60)
    (hpos : 0 < (d : ℝ) + m / 100 + s / 10000) :
    Gen.crs.sexagesimal_to_degrees (-((d : ℝ) + m / 100 + s / 10000))
      = .ok (-((d : ℝ) + m / 60 + s / 3600)) := by
  obtain ⟨h1, h2⟩ := sexagesimal_abs d m s hm hs0 hs
  have hsec : (((d : ℝ) + m / 100 + s / 10000 - d) * 100 - m) * 100 = s := by ring
  have hm' : (m : ℝ) < 60 := by exact_mod_cast hm
  unfold Gen.crs.sexagesimal_to_degrees
  have hn : -((d : ℝ) + m / 100 + s / 10000) < 0 := by linarith
  simp only [show Num.isSignNegative (-((d : ℝ) + m / 100 + s / 10000)) = true from decide_eq_true hn,
    if_true, num_abs, abs_neg, abs_of_pos hpos, num_floor, h1]
  norm_num only [num_ofScientific, Int.cast_natCast] at h2 ⊢
  simp only [h2, Int.cast_natCast, hsec]
  rw [if_neg (not_lt.2 hs0)]
  rw [if_neg]
  · simp [pure, Except.pure, bind, Except.bind]
  · rintro (h | h)
    · linarith
    · linarith

/-- A minute field of 60 to 99 is refused: `d + m/100 + s/10000` with `60 ≤ m < 100` is not an angle. -/
theorem sexagesimal_refuses_minutes (d m : ℕ) (s : ℝ) (hm : 60 ≤ m) (hm2 : m < 100) (hs0 : 0 ≤ s) (hs : s < 99) :
    ∃ e, Gen.crs.sexagesimal_to_degrees ((d : ℝ) + m / 100 + s / 10000) = .error e := by
  have hv : (0 : ℝ) ≤ (d : ℝ) + m / 100 + s / 10000 := by positivity
  have hm' : (60 : ℝ) ≤ m := by exact_mod_cast hm
  have hm99 : (m : ℝ) ≤ 99 := by exact_mod_cast Nat.le_of_lt_succ hm2
  have h1 : ⌊(d : ℝ) + m / 100 + s / 10000⌋ = (d : ℤ) := by
    rw [Int.floor_eq_iff]; push_cast; constructor <;> linarith
  have h2 : ⌊((d : ℝ) + m / 100 + s / 10000 - d) * 100 + 1e-8⌋ = (m : ℤ) := by
    rw [Int.floor_eq_iff]; push_cast; constructor <;> norm_num <;> linarith
  unfold Gen.crs.sexagesimal_to_degrees
  have hn : ¬ ((d : ℝ) + m / 100 + s / 10000 < 0) := not_lt.2 hv
  simp only [show Num.isSignNegative ((d : ℝ) + m / 100 + s / 10000) = false from decide_eq_false hn,
    Bool.false_eq_true, if_false, num_abs, abs_of_nonneg hv, num_floor, h1]
  norm_num only [num_ofScientific, Int.cast_natCast] at h2 ⊢
  have hsec : (((d : ℝ) + m / 100 + s / 10000 - d) * 100 - m) * 100 = s := by ring
  simp only [h2, Int.cast_natCast, hsec]
  rw [if_neg (not_lt.2 hs0), if_pos (Or.inl hm')]
  exact ⟨_, rfl⟩

/-- A unit whose factor is that of the degree hands the value on unchanged (no `* π/180 * 180/π` noise), unless
the unit is named sexagesimal. -/
theorem degree_unit_is_identity (v : ℝ) (name : String)
    (hn : Rs.contains (Rs.lower name) (Rs.pStr "sexagesimal") = false) :
    Gen.crs.to_degrees v (some (Real.pi / 180)) name = .ok v := by
  unfold Gen.crs.to_degrees
  norm_num [hn, num_ofScientific, pure, Except.pure]

/-- Any other angle unit: the value times the factor (radians per unit), written back in degrees. -/
theorem other_angle_unit (v f : ℝ) (name : String)
    (hn : Rs.contains (Rs.lower name) (Rs.pStr "sexagesimal") = false) (hf : 1e-12 ≤ |f - Real.pi / 180|) :
    Gen.crs.to_degrees v (some f) name = .ok (v * f * (180 / Real.pi)) := by
  unfold Gen.crs.to_degrees
  norm_num [hn, num_ofScientific, pure, Except.pure, Rs.toDegrees] at hf ⊢
  intro h
  exact absurd h (not_lt.2 hf)

/-- A value in grads (factor `π/200`, EPSG 9105) comes out as nine tenths of itself in degrees. -/
theorem grads_to_degrees (v : ℝ) (name : String)
    (hn : Rs.contains (Rs.lower name) (Rs.pStr "sexagesimal") = false) :
    Gen.crs.to_degrees v (some (Real.pi / 200)) name = .ok (v * 9 / 10) := by
  have hpi := Real.pi_gt_three
  rw [other_angle_unit v _ name hn]
  · congr 1
    field_simp
    ring
  · have h : Real.pi / 200 - Real.pi / 180 = -(Real.pi / 1800) := by ring
    rw [h, abs_neg, abs_of_pos (by positivity)]
    norm_num
    linarith

/-- A Helmert term in its database unit, turned into the target unit: the same physical quantity,
`answer * target = value * factor`; zero stays zero whatever the unit. -/
theorem scale_unit_keeps_quantity (v f t : ℝ) (ht : t ≠ 0) :
    ∃ r, Gen.crs.scale_unit v (some f) t = .ok r ∧ r * t = v * f := by
  unfold Gen.crs.scale_unit
  by_cases hv : v = 0
  · refine ⟨0, ?_, by simp [hv]⟩
    rw [if_pos (show Num.eq v (0.0 : ℝ) from by norm_num [hv, num_ofScientific])]
    norm_num [pure, Except.pure, num_ofScientific]
  · refine ⟨v * f / t, ?_, by field_simp⟩
    rw [if_neg (show ¬ Num.eq v (0.0 : ℝ) from by norm_num [hv, num_ofScientific])]
    norm_num [ht, num_ofScientific, pure, Except.pure, bind, Except.bind, Rs.okOr]

end ProjProofs.CrsTextG6
