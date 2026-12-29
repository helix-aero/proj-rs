import ProjProofs.Core.EngineRadii

/-! # `+ellps=NAME` with an override: what stays from the table -/

set_option linter.all false
set_option linter.deprecated false

namespace ProjModel.Gen.engine.ParamG5

open LotC ellipsoid

private theorem given_named (p : Params) (name : String) (base : Ellipsoid ℝ)
    (hR : Params.flag (α := ℝ) p "R" = false) (he : Params.text (α := ℝ) p "ellps" = some name)
    (hn : named_ellipsoid (α := ℝ) name = .ok base) (na : Option ℝ)
    (ha : Params.number (α := ℝ) p "a" = .ok na) (hpos : 0 < na.getD base.a) :
    given_ellipsoid (α := ℝ) p =
      (shape_es p base.es (na.getD base.a) >>= fun es =>
        Except.mapError (ell_err (α := ℝ)) (Ellipsoid.try_from_a_es (na.getD base.a) es)) := by
  unfold given_ellipsoid
  simp [hR, he, hn, ha, bind, Except.bind, pure, Except.pure, Ellipsoid.es', Ellipsoid.a', hpos.not_ge,
    throw, throwThe, MonadExceptOf.throw, show (0.0 : ℝ) = 0 by norm_num]

private theorem no_shape (p : Params) (es a : ℝ)
    (n0 : Params.number (α := ℝ) p "rf" = .ok none) (n1 : Params.number (α := ℝ) p "f" = .ok none)
    (n2 : Params.number (α := ℝ) p "es" = .ok none) (n3 : Params.number (α := ℝ) p "e" = .ok none)
    (n4 : Params.number (α := ℝ) p "b" = .ok none) : shape_es p es a = .ok es := by
  unfold shape_es
  simp [n0, n1, n2, n3, n4, bind, Except.bind, pure, Except.pure]

/-- `+ellps=NAME` with no shape key: the flattening (`es`) stays that of the named ellipsoid, and `+a` only
changes the size. -/
theorem ellps_keeps_shape (p : Params) (name : String) (base o : Ellipsoid ℝ)
    (hR : Params.flag (α := ℝ) p "R" = false) (he : Params.text (α := ℝ) p "ellps" = some name)
    (hn : named_ellipsoid (α := ℝ) name = .ok base) (na : Option ℝ)
    (ha : Params.number (α := ℝ) p "a" = .ok na) (hpos : 0 < na.getD base.a)
    (n0 : Params.number (α := ℝ) p "rf" = .ok none) (n1 : Params.number (α := ℝ) p "f" = .ok none)
    (n2 : Params.number (α := ℝ) p "es" = .ok none) (n3 : Params.number (α := ℝ) p "e" = .ok none)
    (n4 : Params.number (α := ℝ) p "b" = .ok none) (h : given_ellipsoid (α := ℝ) p = .ok o) :
    o.a = na.getD base.a ∧ o.es = base.es := by
  rw [given_named p name base hR he hn na ha hpos, no_shape p _ _ n0 n1 n2 n3 n4] at h
  simp only [bind, Except.bind] at h
  cases hb : Ellipsoid.try_from_a_es (na.getD base.a) base.es with
  | error e => rw [hb] at h; cases h
  | ok x =>
    rw [hb] at h
    cases h
    exact ((Ellipsoid.try_from_a_es_spec _ _).1 _ hb).2

/-- `+ellps=NAME +b=…` (no `+a`, no other shape key): the named semi-major axis with the written semi-minor
axis, accepted exactly for `0 < b ≤ a`. -/
theorem ellps_b_override (p : Params) (name : String) (base : Ellipsoid ℝ) (b : ℝ)
    (hR : Params.flag (α := ℝ) p "R" = false) (he : Params.text (α := ℝ) p "ellps" = some name)
    (hn : named_ellipsoid (α := ℝ) name = .ok base) (hpos : 0 < base.a)
    (ha : Params.number (α := ℝ) p "a" = .ok none)
    (n0 : Params.number (α := ℝ) p "rf" = .ok none) (n1 : Params.number (α := ℝ) p "f" = .ok none)
    (n2 : Params.number (α := ℝ) p "es" = .ok none) (n3 : Params.number (α := ℝ) p "e" = .ok none)
    (h : Params.number (α := ℝ) p "b" = .ok (some b)) :
    ((∃ o, given_ellipsoid (α := ℝ) p = .ok o) ↔ 0 < b ∧ b ≤ base.a) ∧
      ∀ o, given_ellipsoid (α := ℝ) p = .ok o → o.a = base.a ∧ Ellipsoid.b o = b := by
  have hs : shape_es p base.es base.a = if b ≤ 0 then .error .NoShape else .ok (1 - (b / base.a) ^ 2) := by
    unfold shape_es
    simp only [n0, n1, n2, n3, h, ha, bind, Except.bind, pure, Except.pure, throw, throwThe,
      MonadExceptOf.throw, Option.getD, num_le, num_eq, show (0.0 : ℝ) = 0 by norm_num]
    by_cases c : b ≤ 0
    · simp [c]
    simp only [c, hpos.not_ge, or_self, if_false]
    by_cases d : b = base.a
    · subst d; simp [hpos.ne']
    · simp only [d, if_false, num_sub, num_div, num_mul, show (2.0 : ℝ) = 2 by norm_num]
      congr 1
      field_simp
      ring
  rw [given_named p name base hR he hn none ha (by simpa using hpos)]
  simp only [Option.getD, hs]
  by_cases c : b ≤ 0
  · simp [if_pos c, bind, Except.bind, c.not_gt]
  simp only [if_neg c, bind, Except.bind]
  rw [not_le] at c
  have hq : 0 < b / base.a := by positivity
  have hle : b / base.a ≤ 1 ↔ b ≤ base.a := by rw [div_le_one hpos]
  have acc : (∃ o, Except.mapError (ell_err (α := ℝ))
      (Ellipsoid.try_from_a_es base.a (1 - (b / base.a) ^ 2)) = .ok o) ↔
      ∃ o, Ellipsoid.try_from_a_es base.a (1 - (b / base.a) ^ 2) = .ok o := by
    cases hb : Ellipsoid.try_from_a_es base.a (1 - (b / base.a) ^ 2) <;> simp [Except.mapError]
  refine ⟨?_, fun o ho => ?_⟩
  · rw [acc, (Ellipsoid.try_from_a_es_spec _ _).2]
    constructor
    · rintro ⟨-, h0, -⟩
      exact ⟨c, hle.mp (by nlinarith)⟩
    · rintro ⟨-, hba⟩
      have := hle.mpr hba
      exact ⟨hpos, by nlinarith, by nlinarith [sq_pos_of_pos hq]⟩
  · cases hb : Ellipsoid.try_from_a_es base.a (1 - (b / base.a) ^ 2) with
    | error e => rw [hb] at ho; cases ho
    | ok x =>
      rw [hb] at ho
      cases ho
      obtain ⟨v, hoa, hoes⟩ := (Ellipsoid.try_from_a_es_spec _ _).1 _ hb
      refine ⟨hoa, ?_⟩
      have hsq : (1 - o.f) ^ 2 = (b / base.a) ^ 2 := by
        have e1 := v.es_f
        rw [hoes] at e1
        nlinarith
      have h0 : 0 ≤ 1 - o.f := by linarith [v.f1]
      have hof : 1 - o.f = b / base.a := (sq_eq_sq₀ h0 hq.le).mp hsq
      have : Ellipsoid.b o = o.a * (1 - o.f) := by simp [Ellipsoid.b, show (1.0 : ℝ) = 1 by norm_num]
      rw [this, hof, hoa]
      field_simp

end ProjModel.Gen.engine.ParamG5
