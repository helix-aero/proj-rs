import ProjProofs.Core.EngineRadii

/-! # What `+a` with a shape parameter becomes: the accepted values and the semi-minor axis -/

set_option linter.all false
set_option linter.deprecated false

namespace ProjModel.Gen.engine.ParamG5

open LotC ellipsoid

/-- With `+a` written and neither `+R` nor `+ellps`, the ellipsoid is `a` with the shape read from the
other keys, starting from a sphere. -/
theorem given_a (p : Params) (a : ℝ) (hR : Params.flag (α := ℝ) p "R" = false)
    (he : Params.text (α := ℝ) p "ellps" = none) (hf : Params.flag (α := ℝ) p "a" = true)
    (ha : Params.number (α := ℝ) p "a" = .ok (some a)) (hpos : 0 < a) :
    given_ellipsoid (α := ℝ) p =
      (shape_es p 0 a >>= fun es => Except.mapError (ell_err (α := ℝ)) (Ellipsoid.try_from_a_es a es)) := by
  have hinh : (DEFAULTS_INHIBITED (α := ℝ)).any (fun key => Params.flag (α := ℝ) p key) = true := by
    rw [Array.any_eq_true']
    exact ⟨"a", by simp [DEFAULTS_INHIBITED], hf⟩
  obtain ⟨o, ho⟩ := (Ellipsoid.try_from_a_es_spec (1.0 : ℝ) 0.0).2.mpr ⟨by norm_num, by norm_num, by norm_num⟩
  have hoes : o.es = 0 := by
    rw [((Ellipsoid.try_from_a_es_spec _ _).1 o ho).2.2]; norm_num
  rw [show (0.0 : ℝ) = 0 by norm_num] at ho
  unfold given_ellipsoid
  simp [hR, he, hinh, hf, ha, ho, Except.mapError, bind, Except.bind, pure, Except.pure, Ellipsoid.es',
    Ellipsoid.a', hoes, hpos.not_ge, throw, throwThe, MonadExceptOf.throw,
    show (0.0 : ℝ) = 0 by norm_num]

private theorem built {a es : ℝ} {o : Ellipsoid ℝ}
    (h : Except.mapError (ell_err (α := ℝ)) (Ellipsoid.try_from_a_es a es) = .ok o) :
    o.a = a ∧ Ellipsoid.b o = a * √(1 - es) ∧ 0 ≤ es ∧ es < 1 := by
  cases hb : Ellipsoid.try_from_a_es a es with
  | error e => rw [hb] at h; cases h
  | ok x =>
    rw [hb] at h
    cases h
    obtain ⟨v, hoa, hoes⟩ := (Ellipsoid.try_from_a_es_spec a es).1 _ hb
    have hex := ((Ellipsoid.try_from_a_es_spec a es).2.mp ⟨_, hb⟩)
    refine ⟨hoa, ?_, hex.2.1, hex.2.2⟩
    have hs : 1 - es = (1 - o.f) ^ 2 := by rw [← hoes, v.es_f]; ring
    rw [hs, Real.sqrt_sq (by linarith [v.f1])]
    simp [Ellipsoid.b, hoa, show (1.0 : ℝ) = 1 by norm_num]

private theorem accepts {a es : ℝ} (ha : 0 < a) :
    (∃ o, Except.mapError (ell_err (α := ℝ)) (Ellipsoid.try_from_a_es a es) = .ok o) ↔ 0 ≤ es ∧ es < 1 := by
  have key : (∃ o, Ellipsoid.try_from_a_es a es = .ok o) ↔ 0 ≤ es ∧ es < 1 := by
    rw [(Ellipsoid.try_from_a_es_spec a es).2]; simp [ha]
  rw [← key]
  cases hb : Ellipsoid.try_from_a_es a es <;> simp [Except.mapError]

/-- `+a +rf`: the port takes every `rf` with `1/2 ≤ rf`, `rf ≠ 1`, so also inverse flattenings below 1,
and then `b = a |1 - 1/rf|`. -/
theorem rf_accepted (p : Params) (a rf : ℝ) (hR : Params.flag (α := ℝ) p "R" = false)
    (he : Params.text (α := ℝ) p "ellps" = none) (hf : Params.flag (α := ℝ) p "a" = true)
    (ha : Params.number (α := ℝ) p "a" = .ok (some a)) (hpos : 0 < a)
    (hrf : Params.number (α := ℝ) p "rf" = .ok (some rf)) :
    ((∃ o, given_ellipsoid (α := ℝ) p = .ok o) ↔ 1 / 2 ≤ rf ∧ rf ≠ 1) ∧
      ∀ o, given_ellipsoid (α := ℝ) p = .ok o → o.a = a ∧ Ellipsoid.b o = a * |1 - 1 / rf| := by
  rw [given_a p a hR he hf ha hpos, shape_es_rf p 0 a rf hrf]
  by_cases h0 : rf ≤ 0
  · simp only [if_pos h0, bind, Except.bind, reduceCtorEq, exists_false, false_iff, false_implies,
      implies_true, and_true]
    intro h; linarith [h.1]
  simp only [if_neg h0, bind, Except.bind]
  rw [not_le] at h0
  have h1 : 1 - (1 - (1 - 1 / rf) ^ 2) = (1 - 1 / rf) ^ 2 := by ring
  have hrr : 1 / rf * rf = 1 := by field_simp
  have hx : 0 < 1 / rf := by positivity
  refine ⟨?_, fun o ho => ?_⟩
  · rw [accepts hpos]
    constructor
    · rintro ⟨hlo, hhi⟩
      replace hlo : 0 ≤ 1 / rf * (2 - 1 / rf) := by linarith [show 1 - (1 - 1 / rf) ^ 2 = 1 / rf * (2 - 1 / rf) by ring]
      constructor
      · have : 1 / rf ≤ 2 := by
          by_contra hc
          nlinarith
        nlinarith
      · intro h; rw [h] at hhi; norm_num at hhi
    · rintro ⟨hlo, hne⟩
      have hle : 1 / rf ≤ 2 := by rw [div_le_iff₀ h0]; linarith
      refine ⟨by nlinarith, ?_⟩
      have : 1 - 1 / rf ≠ 0 := by
        intro h
        apply hne
        have : 1 / rf = 1 := by linarith
        rw [this] at hrr; linarith
      nlinarith [sq_pos_of_ne_zero this]
  · obtain ⟨hoa, hb, -, -⟩ := built ho
    exact ⟨hoa, by rw [hb, h1, Real.sqrt_sq_eq_abs]⟩

/-- `+a +f` (no `+rf`): accepted exactly for `0 ≤ f < 1`, and `b = a (1 - f)`. -/
theorem f_accepted (p : Params) (a f : ℝ) (hR : Params.flag (α := ℝ) p "R" = false)
    (he : Params.text (α := ℝ) p "ellps" = none) (hf : Params.flag (α := ℝ) p "a" = true)
    (ha : Params.number (α := ℝ) p "a" = .ok (some a)) (hpos : 0 < a)
    (n0 : Params.number (α := ℝ) p "rf" = .ok none) (h : Params.number (α := ℝ) p "f" = .ok (some f)) :
    ((∃ o, given_ellipsoid (α := ℝ) p = .ok o) ↔ 0 ≤ f ∧ f < 1) ∧
      ∀ o, given_ellipsoid (α := ℝ) p = .ok o → o.a = a ∧ Ellipsoid.b o = a * (1 - f) := by
  rw [given_a p a hR he hf ha hpos, shape_es_f p 0 a f n0 h]
  by_cases c : 0 ≤ f ∧ f < 1
  swap
  · simp [if_neg c, bind, Except.bind, c]
  simp only [if_pos c, bind, Except.bind]
  have h1 : 1 - f * (2 - f) = (1 - f) ^ 2 := by ring
  refine ⟨?_, fun o ho => ?_⟩
  · rw [accepts hpos]
    refine ⟨fun _ => c, fun _ => ⟨by nlinarith [c.1, c.2], by nlinarith [sq_pos_of_pos (sub_pos.mpr c.2)]⟩⟩
  · obtain ⟨hoa, hb, -, -⟩ := built ho
    exact ⟨hoa, by rw [hb, h1, Real.sqrt_sq (by linarith [c.2])]⟩

/-- `+a +es` (no `+rf`, `+f`): accepted exactly for `0 ≤ es < 1`, and `b = a √(1 - es)`. -/
theorem es_accepted (p : Params) (a es : ℝ) (hR : Params.flag (α := ℝ) p "R" = false)
    (he : Params.text (α := ℝ) p "ellps" = none) (hf : Params.flag (α := ℝ) p "a" = true)
    (ha : Params.number (α := ℝ) p "a" = .ok (some a)) (hpos : 0 < a)
    (n0 : Params.number (α := ℝ) p "rf" = .ok none) (n1 : Params.number (α := ℝ) p "f" = .ok none)
    (h : Params.number (α := ℝ) p "es" = .ok (some es)) :
    ((∃ o, given_ellipsoid (α := ℝ) p = .ok o) ↔ 0 ≤ es ∧ es < 1) ∧
      ∀ o, given_ellipsoid (α := ℝ) p = .ok o → o.a = a ∧ o.es = es ∧ Ellipsoid.b o = a * √(1 - es) := by
  have hs : shape_es p 0 a = if 0 ≤ es ∧ es < 1 then .ok es else .error .NoShape := by
    unfold shape_es
    by_cases c : 0 ≤ es ∧ es < 1 <;>
      simp_all [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw, shape_in_range,
        show (0.0 : ℝ) = 0 by norm_num, show (1.0 : ℝ) = 1 by norm_num]
  rw [given_a p a hR he hf ha hpos, hs]
  by_cases c : 0 ≤ es ∧ es < 1
  swap
  · simp [if_neg c, bind, Except.bind, c]
  simp only [if_pos c, bind, Except.bind]
  refine ⟨?_, fun o ho => ?_⟩
  · rw [accepts hpos]
  · obtain ⟨hoa, hb, -, -⟩ := built ho
    refine ⟨hoa, ?_, hb⟩
    cases hbb : Ellipsoid.try_from_a_es a es with
    | error e => rw [hbb] at ho; cases ho
    | ok x =>
      rw [hbb] at ho
      cases ho
      exact ((Ellipsoid.try_from_a_es_spec a es).1 _ hbb).2.2

/-- `+a +e` (no `+rf`, `+f`, `+es`): accepted exactly for `0 ≤ e < 1`, and `b = a √(1 - e²)`. -/
theorem e_accepted (p : Params) (a e : ℝ) (hR : Params.flag (α := ℝ) p "R" = false)
    (he : Params.text (α := ℝ) p "ellps" = none) (hf : Params.flag (α := ℝ) p "a" = true)
    (ha : Params.number (α := ℝ) p "a" = .ok (some a)) (hpos : 0 < a)
    (n0 : Params.number (α := ℝ) p "rf" = .ok none) (n1 : Params.number (α := ℝ) p "f" = .ok none)
    (n2 : Params.number (α := ℝ) p "es" = .ok none) (h : Params.number (α := ℝ) p "e" = .ok (some e)) :
    ((∃ o, given_ellipsoid (α := ℝ) p = .ok o) ↔ 0 ≤ e ∧ e < 1) ∧
      ∀ o, given_ellipsoid (α := ℝ) p = .ok o → o.a = a ∧ Ellipsoid.b o = a * √(1 - e ^ 2) := by
  have hs : shape_es p 0 a = if 0 ≤ e ∧ e < 1 then .ok (e * e) else .error .NoShape := by
    unfold shape_es
    by_cases c : 0 ≤ e ∧ e < 1 <;>
      simp_all [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw, shape_in_range,
        show (0.0 : ℝ) = 0 by norm_num, show (1.0 : ℝ) = 1 by norm_num]
  rw [given_a p a hR he hf ha hpos, hs]
  by_cases c : 0 ≤ e ∧ e < 1
  swap
  · simp [if_neg c, bind, Except.bind, c]
  simp only [if_pos c, bind, Except.bind]
  refine ⟨?_, fun o ho => ?_⟩
  · rw [accepts hpos]
    exact ⟨fun _ => c, fun _ => ⟨mul_self_nonneg e, by nlinarith [c.1, c.2]⟩⟩
  · obtain ⟨hoa, hb, -, -⟩ := built ho
    exact ⟨hoa, by rw [hb, sq]⟩

/-- `+a +b` (no other shape key): accepted exactly for `0 < b ≤ a`, and the semi-minor axis is the `b` written. -/
theorem b_accepted (p : Params) (a b : ℝ) (hR : Params.flag (α := ℝ) p "R" = false)
    (he : Params.text (α := ℝ) p "ellps" = none) (hf : Params.flag (α := ℝ) p "a" = true)
    (ha : Params.number (α := ℝ) p "a" = .ok (some a)) (hpos : 0 < a)
    (n0 : Params.number (α := ℝ) p "rf" = .ok none) (n1 : Params.number (α := ℝ) p "f" = .ok none)
    (n2 : Params.number (α := ℝ) p "es" = .ok none) (n3 : Params.number (α := ℝ) p "e" = .ok none)
    (h : Params.number (α := ℝ) p "b" = .ok (some b)) :
    ((∃ o, given_ellipsoid (α := ℝ) p = .ok o) ↔ 0 < b ∧ b ≤ a) ∧
      ∀ o, given_ellipsoid (α := ℝ) p = .ok o → o.a = a ∧ Ellipsoid.b o = b := by
  have hs : shape_es p 0 a = if b ≤ 0 then .error .NoShape else .ok (1 - (b / a) ^ 2) := by
    unfold shape_es
    simp only [n0, n1, n2, n3, h, ha, bind, Except.bind, pure, Except.pure, throw, throwThe,
      MonadExceptOf.throw, Option.getD, num_le, num_eq, show (0.0 : ℝ) = 0 by norm_num]
    by_cases c : b ≤ 0
    · simp [c]
    simp only [c, hpos.not_ge, or_self, if_false]
    by_cases d : b = a
    · subst d; simp [hpos.ne']
    · simp only [d, if_false, num_sub, num_div, num_mul, show (2.0 : ℝ) = 2 by norm_num]
      congr 1
      field_simp
      ring
  rw [given_a p a hR he hf ha hpos, hs]
  by_cases c : b ≤ 0
  · simp [if_pos c, bind, Except.bind, c.not_gt]
  simp only [if_neg c, bind, Except.bind]
  rw [not_le] at c
  have hq : 0 < b / a := by positivity
  have hle : b / a ≤ 1 ↔ b ≤ a := by rw [div_le_one hpos]
  refine ⟨?_, fun o ho => ?_⟩
  · rw [accepts hpos]
    constructor
    · rintro ⟨h0, -⟩
      exact ⟨c, hle.mp (by nlinarith)⟩
    · rintro ⟨-, hba⟩
      have := hle.mpr hba
      exact ⟨by nlinarith, by nlinarith [sq_pos_of_pos hq]⟩
  · obtain ⟨hoa, hb, -, -⟩ := built ho
    refine ⟨hoa, ?_⟩
    rw [hb, show 1 - (1 - (b / a) ^ 2) = (b / a) ^ 2 by ring, Real.sqrt_sq hq.le]
    field_simp

/-- `+R` overrules every other key: accepted exactly for a positive number, and the result is the sphere of
that radius. A bare `+R`, or `+R=0`, is refused. -/
theorem radius_accepted (p : Params) (v : Option ℝ) (hR : Params.flag (α := ℝ) p "R" = true)
    (h : Params.number (α := ℝ) p "R" = .ok v) :
    ((∃ o, given_ellipsoid (α := ℝ) p = .ok o) ↔ 0 < v.getD 0) ∧
      ∀ o, given_ellipsoid (α := ℝ) p = .ok o → o.a = v.getD 0 ∧ o.es = 0 ∧ Ellipsoid.b o = v.getD 0 := by
  have hg : given_ellipsoid (α := ℝ) p =
      Except.mapError (ell_err (α := ℝ)) (Ellipsoid.try_from_a_es (v.getD 0) 0) := by
    unfold given_ellipsoid
    simp only [hR, if_true, h, bind, Except.bind, pure, Except.pure, show (0.0 : ℝ) = 0 by norm_num]
  rw [hg]
  refine ⟨?_, fun o ho => ?_⟩
  · have : (∃ o, Except.mapError (ell_err (α := ℝ)) (Ellipsoid.try_from_a_es (v.getD 0) 0) = .ok o) ↔
        ∃ o, Ellipsoid.try_from_a_es (v.getD 0) (0 : ℝ) = .ok o := by
      cases hb : Ellipsoid.try_from_a_es (v.getD 0) (0 : ℝ) <;> simp [Except.mapError]
    rw [this, (Ellipsoid.try_from_a_es_spec _ _).2]
    simp
  · obtain ⟨hoa, hb, -, -⟩ := built ho
    refine ⟨hoa, ?_, by simpa using hb⟩
    cases hbb : Ellipsoid.try_from_a_es (v.getD 0) (0 : ℝ) with
    | error e => rw [hbb] at ho; cases ho
    | ok x =>
      rw [hbb] at ho
      cases ho
      exact ((Ellipsoid.try_from_a_es_spec _ _).1 _ hbb).2.2

end ProjModel.Gen.engine.ParamG5
