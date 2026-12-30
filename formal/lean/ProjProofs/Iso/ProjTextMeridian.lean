import ProjProofs.Reals
import ProjModel.Gen.iso19111.projstring.s02
import ProjModel.Gen.iso19111.projstring.s03

/-! # CRS to PROJ string: what `+pm=` says -/

namespace ProjProofs.ProjTextG6

open ProjModel Gen.iso19111.projstring Gen.iso19111.model

set_option linter.unusedSimpArgs false

private noncomputable abbrev pms : List (String × ℝ) := (PRIME_MERIDIANS (α := ℝ)).toList

/-- Two longitudes of the table closer than a millionth of a degree are the same entry's. -/
private theorem table_separated :
    ∀ a ∈ pms, ∀ b ∈ pms, |a.2 - b.2| < 1 / 1000000 → a.1 = b.1 := by
  simp only [pms, PRIME_MERIDIANS, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff,
    implies_true, and_true, num_ofScientific]
  norm_num [abs_lt]

private theorem close_degrees (x y : ℝ) (h : |x * (Real.pi / 180) - y * (Real.pi / 180)| < 2e-10) :
    |x - y| < 1 / 1000000 := by
  have hpi := Real.pi_gt_three
  have e : x * (Real.pi / 180) - y * (Real.pi / 180) = (x - y) * (Real.pi / 180) := by ring
  rw [e, abs_mul, abs_of_pos (by positivity : (0:ℝ) < Real.pi / 180)] at h
  have h0 := abs_nonneg (x - y)
  have : |x - y| * (1 / 60) ≤ |x - y| * (Real.pi / 180) := by
    apply mul_le_mul_of_nonneg_left _ h0
    linarith
  norm_num at h ⊢
  linarith

private theorem name_spec (r : ℝ) (name : String) (h : well_known_pm_name (α := ℝ) r = some name) :
    ∃ degrees, (name, degrees) ∈ pms ∧ |r - degrees * (Real.pi / 180)| < 1e-10 := by
  unfold well_known_pm_name at h
  rw [Option.map_eq_some_iff] at h
  obtain ⟨⟨n, d⟩, hf, rfl⟩ := h
  refine ⟨d, ?_, ?_⟩
  · exact Array.mem_toList_iff.2 (Array.mem_of_find?_eq_some hf)
  · have := Array.find?_some hf
    norm_num [Rs.toRadians, num_ofScientific] at this ⊢
    exact this

/-- Every entry of the table is found again under its own name, from any longitude within `1e-10` radian of
it: no two names compete. -/
theorem pm_name_round_trip (name : String) (degrees r : ℝ)
    (hm : (name, degrees) ∈ (PRIME_MERIDIANS (α := ℝ)).toList)
    (hr : |r - degrees * (Real.pi / 180)| < 1e-10) :
    well_known_pm_name (α := ℝ) r = some name := by
  have hfound : ((PRIME_MERIDIANS (α := ℝ)).find?
      (fun x => decide (Num.abs (r - Rs.toRadians x.2) < (1.0e-10 : ℝ)))).isSome := by
    rw [Array.find?_isSome]
    refine ⟨(name, degrees), Array.mem_toList_iff.1 hm, ?_⟩
    norm_num [Rs.toRadians, num_ofScientific] at hr ⊢
    exact hr
  obtain ⟨⟨n, d⟩, hf⟩ := Option.isSome_iff_exists.1 hfound
  have h1 : well_known_pm_name (α := ℝ) r = some n := by
    unfold well_known_pm_name
    exact Option.map_eq_some_iff.2 ⟨(n, d), hf, rfl⟩
  obtain ⟨d', hm', hr'⟩ := name_spec r n h1
  rw [h1]
  congr 1
  refine table_separated (n, d') hm' (name, degrees) hm (close_degrees _ _ ?_)
  have a := abs_sub_lt_iff.1 hr
  have b := abs_sub_lt_iff.1 hr'
  rw [abs_sub_lt_iff]
  norm_num at a b ⊢
  constructor <;> linarith [a.1, a.2, b.1, b.2]

/-- What is written for a longitude of `r` radians, completely: nothing exactly for Greenwich (`r = 0`);
otherwise `pm=` with a name of the table within `1e-10` radian, or the longitude in degrees. -/
theorem pm_written (r : ℝ) :
    (r = 0 ∧ prime_meridian_radians_params r = none) ∨
    (r ≠ 0 ∧ (∃ name degrees, prime_meridian_radians_params r = some ("pm", name) ∧
      (name, degrees) ∈ (PRIME_MERIDIANS (α := ℝ)).toList ∧ |r - degrees * (Real.pi / 180)| < 1e-10)) ∨
    (r ≠ 0 ∧ (∀ entry ∈ (PRIME_MERIDIANS (α := ℝ)).toList, 1e-10 ≤ |r - entry.2 * (Real.pi / 180)|) ∧
      prime_meridian_radians_params r
        = some ("pm", Gen.iso19111.pipeline.proj_number (r * (180 / Real.pi)))) := by
  by_cases h0 : r = 0
  · left
    refine ⟨h0, ?_⟩
    unfold prime_meridian_radians_params
    rw [if_pos (show Num.eq r (0.0 : ℝ) by norm_num [h0, num_ofScientific])]
    rfl
  right
  have hz : ¬ Num.eq r (0.0 : ℝ) := by norm_num [h0, num_ofScientific]
  rcases hn : well_known_pm_name (α := ℝ) r with _ | name
  · right
    refine ⟨h0, ?_, ?_⟩
    · intro entry he
      by_contra hc
      rw [pm_name_round_trip entry.1 entry.2 r he (not_le.1 hc)] at hn
      cases hn
    · unfold prime_meridian_radians_params
      rw [if_neg hz]
      have e : r / (UnitOfMeasure.conversion_to_si (α := ℝ) (UnitOfMeasure.degree (α := ℝ)))
          = r * (180 / Real.pi) := by
        show r / (Real.pi / (180.0 : ℝ)) = _
        norm_num [num_ofScientific]
        ring
      simp only [hn, Id.run, pure_bind, e]
      rfl
  · left
    obtain ⟨d, hm, hr⟩ := name_spec r name hn
    refine ⟨h0, name, d, ?_, hm, hr⟩
    unfold prime_meridian_radians_params
    rw [if_neg hz]
    simp only [hn]
    rfl

private theorem names_unique : ∀ a ∈ pms, ∀ b ∈ pms, a.1 = b.1 → a.2 = b.2 := by
  simp only [pms, PRIME_MERIDIANS, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff,
    implies_true, and_true]
  simp (config := { decide := true })

private theorem write_named (name : String) (degrees : ℝ)
    (hm : (name, degrees) ∈ (PRIME_MERIDIANS (α := ℝ)).toList) (hd : degrees ≠ 0) :
    prime_meridian_radians_params (degrees * (Real.pi / 180)) = some ("pm", name) := by
  have hz : ¬ Num.eq (degrees * (Real.pi / 180)) (0.0 : ℝ) := by
    norm_num [num_ofScientific, hd, Real.pi_ne_zero]
  have hn := pm_name_round_trip name degrees (degrees * (Real.pi / 180)) hm (by norm_num)
  unfold prime_meridian_radians_params
  rw [if_neg hz]
  simp only [hn]
  rfl

/-- The built-in Paris meridian, stored as `2.5969213` grads, is written `+pm=paris`: it is within the
`1e-10` radian of the table's `2°20'14.025"`. -/
theorem paris_written_by_name :
    prime_meridian_params (PrimeMeridian.paris (α := ℝ)) = some ("pm", "paris") := by
  have hm : ("paris", ((2.0 : ℝ) + ((20.0 : ℝ) / (60.0 : ℝ))) + ((14.025 : ℝ) / (3600.0 : ℝ)))
      ∈ (PRIME_MERIDIANS (α := ℝ)).toList := by
    unfold PRIME_MERIDIANS
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
  have hr : PrimeMeridian.paris.longitude'.si_value = (2.5969213 : ℝ) * (Real.pi / 200.0) := rfl
  unfold prime_meridian_params
  rw [hr]
  have hpos : (0 : ℝ) < (2.5969213 : ℝ) * (Real.pi / 200.0) := by
    have := Real.pi_pos
    norm_num [num_ofScientific]
    positivity
  have hn := pm_name_round_trip "paris" _ ((2.5969213 : ℝ) * (Real.pi / 200.0)) hm (by
    have h3 := Real.pi_lt_d2
    have h4 := Real.pi_pos
    norm_num [num_ofScientific]
    rw [abs_sub_lt_iff]
    constructor <;> linarith)
  unfold prime_meridian_radians_params
  rw [if_neg (show ¬ Num.eq ((2.5969213 : ℝ) * (Real.pi / 200.0)) (0.0 : ℝ) by
    have := hpos.ne'
    norm_num [num_ofScientific] at this ⊢)]
  simp only [hn]
  rfl

/-- Read then write: `+pm=name` of a table entry other than Greenwich, `name` not itself readable as an angle
and not `paris`, gives a meridian at the table's degrees which is written `+pm=name` again. -/
theorem pm_read_then_written (name : String) (degrees : ℝ)
    (hm : (name, degrees) ∈ (PRIME_MERIDIANS (α := ℝ)).toList) (hd : degrees ≠ 0) (hp : name ≠ "paris")
    (he : name.isEmpty = false) (hnum : angular_value (α := ℝ) name = none) :
    ∃ m, prime_meridian_from_proj (α := ℝ) #[("pm", name)] = .ok (some m) ∧
      m.longitude.value = degrees ∧ m.longitude.unit = UnitOfMeasure.degree ∧
      prime_meridian_params m = some ("pm", name) := by
  have htok : token (α := ℝ) #[("pm", name)] "pm" = name := by simp [token]
  have hfound : ((PRIME_MERIDIANS (α := ℝ)).find? (fun x => decide (x.1 = name))).isSome := by
    rw [Array.find?_isSome]
    exact ⟨(name, degrees), Array.mem_toList_iff.1 hm, by simp⟩
  obtain ⟨⟨n, d⟩, hf⟩ := Option.isSome_iff_exists.1 hfound
  have hn : n = name := by simpa using Array.find?_some hf
  have hd' : d = degrees :=
    names_unique (n, d) (Array.mem_toList_iff.2 (Array.mem_of_find?_eq_some hf)) (name, degrees) hm hn
  rw [hd'] at hf
  unfold prime_meridian_from_proj
  simp only [htok, he, Bool.false_eq_true, if_false, hnum, if_neg hp, hf, Rs.okOr, pure_bind, bind,
    Except.bind, pure, Except.pure]
  split
  all_goals
    refine ⟨_, rfl, rfl, rfl, ?_⟩
    show prime_meridian_radians_params (degrees * (Real.pi / (180.0 : ℝ))) = some ("pm", name)
    rw [show (180.0 : ℝ) = 180 by norm_num [num_ofScientific]]
    exact write_named name degrees hm hd

end ProjProofs.ProjTextG6
