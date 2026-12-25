import ProjProofs.LemmasB
import ProjModel.Gen.ellipsoid

/-! # `ellipsoid`: the parameters of the ellipsoid -/

namespace ProjModel.Gen.ellipsoid

open Real LemmasB

/-- The relations every built ellipsoid satisfies. -/
structure Ellipsoid.Valid (o : Ellipsoid ℝ) : Prop where
  a : 0 < o.a
  ra : o.ra * o.a = 1
  f0 : 0 ≤ o.f
  f1 : o.f < 1
  e0 : 0 ≤ o.e
  e1 : o.e < 1
  es : o.es = o.e ^ 2
  /-- `es = f (2 - f)` -/
  es_f : o.es = o.f * (2 - o.f)
  /-- the third flattening `n = f / (2 - f)` -/
  n : o.n = o.f / (2 - o.f)

/-- `tan²(asin(e) / 2)` is `f / (2 - f)`, that is `(a - b) / (a + b)`. -/
theorem third_flattening_eq {f e : ℝ} (f1 : f < 1) (f0 : 0 ≤ f) (he0 : 0 ≤ e) (he : e ^ 2 = f * (2 - f)) :
    third_flattening e = f / (2 - f) := by
  have he1 : e ≤ 1 := by nlinarith [sq_nonneg (1 - f)]
  unfold third_flattening
  num_goal
  have hc : cos (arcsin e) = 1 - f := by
    rw [cos_arcsin, show 1 - e ^ 2 = (1 - f) ^ 2 by rw [he]; ring, sqrt_sq (by linarith)]
  have ha0 : 0 ≤ arcsin e := arcsin_nonneg.mpr he0
  have ha1 : arcsin e ≤ π / 2 := arcsin_le_pi_div_two e
  have hp := pi_pos
  have h2 : 0 < cos (arcsin e / 2) := cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have h3 : cos (arcsin e / 2) ^ 2 = (2 - f) / 2 := by
    have := cos_two_mul (arcsin e / 2)
    rw [mul_div_cancel₀ _ (two_ne_zero), hc] at this
    linarith
  have h4 : sin (arcsin e / 2) ^ 2 = f / 2 := by linarith [sin_sq_add_cos_sq (arcsin e / 2)]
  rw [← sq, tan_eq_sin_div_cos, div_pow, h3, h4]
  field_simp

/-- `try_new` accepts `a > 0` and `1/f > 1`, and nothing else; what it builds satisfies the relations. -/
theorem Ellipsoid.try_new_spec (a invf : ℝ) :
    (∀ o, Ellipsoid.try_new a invf = .ok o → o.Valid ∧ o.a = a ∧ o.f = 1 / invf) ∧
      ((∃ o, Ellipsoid.try_new a invf = .ok o) ↔ 0 < a ∧ 1 < invf) := by
  unfold Ellipsoid.try_new
  num_goal
  by_cases ha : a ≤ 0
  · simp only [ite_eq_left ha, reduceCtorEq, false_implies, implies_true, exists_false, true_and, false_iff]
    intro h; linarith [h.1]
  by_cases hf : invf ≤ 1
  · simp only [ite_eq_right ha, ite_eq_left hf, reduceCtorEq, false_implies, implies_true, exists_false, true_and,
      false_iff]
    intro h; linarith [h.2]
  rw [ite_eq_right ha, ite_eq_right hf]
  rw [not_le] at ha hf
  have h0 : 0 < invf := by linarith
  have f0 : 0 ≤ 1 / invf := by positivity
  have f1 : 1 / invf < 1 := by rw [div_lt_one h0]; exact hf
  have hes : 0 ≤ 1 / invf * (2 - 1 / invf) := mul_nonneg f0 (by linarith)
  refine ⟨?_, ⟨fun _ => ⟨ha, hf⟩, fun _ => ⟨_, rfl⟩⟩⟩
  intro o h
  simp only [Except.ok.injEq] at h
  subst h
  refine ⟨⟨ha, by field_simp, f0, f1, sqrt_nonneg _, ?_, (sq_sqrt hes).symm, rfl, ?_⟩, rfl, rfl⟩
  · rw [sqrt_lt' one_pos]
    nlinarith [sq_pos_of_pos (sub_pos.mpr f1)]
  · exact third_flattening_eq f1 f0 (sqrt_nonneg _) (sq_sqrt hes)

/-- `try_from_a_es` accepts `a > 0` and `0 ≤ es < 1`, and nothing else; what it builds satisfies the relations. -/
theorem Ellipsoid.try_from_a_es_spec (a es : ℝ) :
    (∀ o, Ellipsoid.try_from_a_es a es = .ok o → o.Valid ∧ o.a = a ∧ o.es = es) ∧
      ((∃ o, Ellipsoid.try_from_a_es a es = .ok o) ↔ 0 < a ∧ 0 ≤ es ∧ es < 1) := by
  unfold Ellipsoid.try_from_a_es
  num_goal
  by_cases ha : a ≤ 0
  · simp only [ite_eq_left ha, reduceCtorEq, false_implies, implies_true, exists_false, true_and, false_iff]
    intro h; linarith [h.1]
  by_cases hf : 0 ≤ es ∧ es < 1
  swap
  · have hd : ¬ (decide (0 ≤ es) && decide (es < 1)) = true := by simpa using hf
    simp only [ite_eq_right ha, ite_eq_left hd, reduceCtorEq, false_implies, implies_true, exists_false, true_and,
      false_iff]
    exact fun h => hf h.2
  have hd : ¬ ¬ (decide (0 ≤ es) && decide (es < 1)) = true := by simpa using hf
  rw [ite_eq_right ha, ite_eq_right hd]
  rw [not_le] at ha
  obtain ⟨h0, h1⟩ := hf
  have hfl : (if es = 0 then 0 else 1 - √(1 - es)) = 1 - √(1 - es) := by
    split
    · rename_i h; rw [h]; simp
    · rfl
  rw [hfl]
  have hs : √(1 - es) ^ 2 = 1 - es := sq_sqrt (by linarith)
  have hs0 : 0 < √(1 - es) := sqrt_pos.mpr (by linarith)
  have hs1 : √(1 - es) ≤ 1 := sqrt_le_iff.mpr ⟨by norm_num, by linarith⟩
  refine ⟨?_, ⟨fun _ => ⟨ha, h0, h1⟩, fun _ => ⟨_, rfl⟩⟩⟩
  intro o h
  simp only [Except.ok.injEq] at h
  subst h
  have hef : es = (1 - √(1 - es)) * (2 - (1 - √(1 - es))) := by linarith
  refine ⟨⟨ha, by field_simp, by linarith, by linarith, sqrt_nonneg _, ?_, (sq_sqrt h0).symm, hef, ?_⟩, rfl, rfl⟩
  · rw [sqrt_lt' one_pos]; linarith
  · exact third_flattening_eq (by linarith) (by linarith) (sqrt_nonneg _) (by rw [sq_sqrt h0]; exact hef)

/-- The derived quantities: `b = a (1 - f) > 0`, `b² = a² (1 - es)`, `e'² = es / (1 - es) = (a² - b²) / b²`,
`n = (a - b) / (a + b)` and `0 ≤ n < 1`. -/
theorem Ellipsoid.derived (o : Ellipsoid ℝ) (h : o.Valid) :
    0 < Ellipsoid.b o ∧ Ellipsoid.b o ^ 2 = o.a ^ 2 * Ellipsoid.one_es o ∧
      Ellipsoid.e2s o = (o.a ^ 2 - Ellipsoid.b o ^ 2) / Ellipsoid.b o ^ 2 ∧
      o.n = (o.a - Ellipsoid.b o) / (o.a + Ellipsoid.b o) ∧ 0 ≤ o.n ∧ o.n < 1 := by
  obtain ⟨ha, -, f0, f1, -, -, -, hes, hn⟩ := h
  have hf : 0 < 1 - o.f := by linarith
  have hf2 : 0 < 2 - o.f := by linarith
  unfold Ellipsoid.b Ellipsoid.one_es Ellipsoid.e2s
  num_goal
  have h1 : 1 - o.es = (1 - o.f) ^ 2 := by rw [hes]; ring
  refine ⟨by positivity, by rw [h1]; ring, ?_, ?_, ?_, ?_⟩
  · rw [h1, hes]; field_simp; ring
  · rw [hn, show o.a + o.a * (1 - o.f) = o.a * (2 - o.f) by ring]; field_simp; ring
  · rw [hn]; positivity
  · rw [hn, div_lt_one hf2]; linarith

/-- The two ellipsoids of the program exist: neither falls back on the default value. -/
theorem grs80_wgs84 : (Ellipsoid.grs80 (α := ℝ)).Valid ∧ (Ellipsoid.wgs84 (α := ℝ)).Valid := by
  constructor
  · obtain ⟨o, h⟩ := (Ellipsoid.try_new_spec 6378137.0 298.257222101).2.mpr ⟨by norm_num, by norm_num⟩
    have : Ellipsoid.grs80 (α := ℝ) = o := by unfold Ellipsoid.grs80; rw [h]; rfl
    rw [this]
    exact ((Ellipsoid.try_new_spec _ _).1 o h).1
  · obtain ⟨o, h⟩ := (Ellipsoid.try_new_spec 6378137.0 298.257223563).2.mpr ⟨by norm_num, by norm_num⟩
    have : Ellipsoid.wgs84 (α := ℝ) = o := by unfold Ellipsoid.wgs84; rw [h]; rfl
    rw [this]
    exact ((Ellipsoid.try_new_spec _ _).1 o h).1

end ProjModel.Gen.ellipsoid
