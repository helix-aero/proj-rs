import ProjProofs.LemmasC
import ProjModel.Gen.gie_api.s17

/-! # `gie_api`: every factor given -/

set_option linter.unusedSimpArgs false

namespace ProjModel.Q4Tissot

open Gen.gie_api LotC

/-- What a caller can count on in the factors of a point: the half axes of the ellipse of distortion are in order and the great one is not negative, the angles are
those of an arc sine (`theta'` at most a right angle, `omega` at most two), and the convergence is at most half a turn. -/
structure Q4Sane (f : Factors ℝ) : Prop where
  axes : f.tissot_semiminor ≤ f.tissot_semimajor
  major : 0 ≤ f.tissot_semimajor
  sum : 0 ≤ f.tissot_semimajor + f.tissot_semiminor
  theta : |f.meridian_parallel_angle| ≤ Real.pi / 2
  omega : |f.angular_distortion| ≤ Real.pi
  convergence : |f.meridian_convergence| ≤ Real.pi

theorem q4_aasin (v r : ℝ) (h : Gen.projmath.aasin v = .ok r) : |r| ≤ Real.pi / 2 := by
  have p := Real.pi_pos
  have e : (Rs.fracPi2 : ℝ) = Real.pi / 2 := fracPi2_real
  have q : |Real.pi / 2| ≤ Real.pi / 2 := le_of_eq (abs_of_pos (by positivity))
  unfold Gen.projmath.aasin at h
  dsimp only at h
  split at h
  · split at h
    · cases h
    · cases h
      rw [e]
      split
      · show |-(Real.pi / 2)| ≤ _
        rw [abs_neg]; exact q
      · exact q
  · cases h
    exact abs_le.2 ⟨Real.neg_pi_div_two_le_arcsin v, Real.arcsin_le_pi_div_two v⟩

theorem q4_of_mapError {ε ε' β : Type} {f : ε → ε'} {x : Except ε β} {a : β} (h : Except.mapError f x = .ok a) : x = .ok a := by
  cases x with
  | error _ => cases h
  | ok _ => cases h; rfl

/-- The end of `factors_from_derivatives`, from the first arc sine on. -/
theorem q4_tail (sine s k hs conv x_l y_p x_p y_l : ℝ) (f : Factors ℝ)
    (h : (do
      let t'2 ← Except.mapError (fun (() : Unit) => Gen.engine.TransformError.OutsideDomain) (Gen.projmath.aasin sine)
      let thetap := t'2
      let mut t := (k * k) + (hs * hs)
      let a_axis := Num.sqrt (t + ((2.0 : ℝ) * s))
      t := t - ((2.0 : ℝ) * s)
      let t'3 := if t > (0.0 : ℝ) then (Num.sqrt t) else (0.0 : ℝ)
      let b := (0.5 : ℝ) * (a_axis - t'3)
      let a_axis'4 := (0.5 : ℝ) * (a_axis + t'3)
      let t'5 ← Except.mapError (fun (() : Unit) => Gen.engine.TransformError.OutsideDomain) (Gen.projmath.aasin ((a_axis'4 - b) / (a_axis'4 + b)))
      let omega := (2.0 : ℝ) * t'5
      return ({ meridional_scale := hs, parallel_scale := k, areal_scale := s, angular_distortion := omega, meridian_parallel_angle := thetap, meridian_convergence := conv, tissot_semimajor := a_axis'4, tissot_semiminor := b, dx_dlam := x_l, dx_dphi := x_p, dy_dlam := y_l, dy_dphi := y_p } : Factors ℝ) : Except _ _) = .ok f)
    (hc : |conv| ≤ Real.pi) : Q4Sane f := by
  obtain ⟨theta, h1, h⟩ := bind_eq_ok h
  dsimp only at h
  obtain ⟨om, h2, h⟩ := bind_eq_ok h
  cases h
  have t1 := q4_aasin _ _ (q4_of_mapError h1)
  have t2 := q4_aasin _ _ (q4_of_mapError h2)
  have half : (0.5 : ℝ) = 1 / 2 := by norm_num
  have two : (2.0 : ℝ) = 2 := by norm_num
  have zero : (0.0 : ℝ) = 0 := by norm_num
  set A : ℝ := Num.sqrt (k * k + hs * hs + 2.0 * s) with hA
  set T : ℝ := if k * k + hs * hs - 2.0 * s > (0.0 : ℝ) then Num.sqrt (k * k + hs * hs - 2.0 * s) else (0.0 : ℝ) with hT
  have a0 : 0 ≤ A := Real.sqrt_nonneg _
  have t0 : 0 ≤ T := by
    rw [hT]; split
    · exact Real.sqrt_nonneg _
    · rw [zero]
  refine ⟨?_, ?_, ?_, t1, ?_, hc⟩
  · show 0.5 * (A - T) ≤ 0.5 * (A + T)
    rw [half]; linarith
  · show 0 ≤ 0.5 * (A + T)
    rw [half]; linarith
  · show 0 ≤ 0.5 * (A + T) + 0.5 * (A - T)
    rw [half]; linarith
  · show |2.0 * om| ≤ Real.pi
    rw [two, abs_mul, abs_two]; linarith

theorem q4_derivatives (x_l y_p x_p y_l lat es one_es : ℝ) (f : Factors ℝ) (h : factors_from_derivatives x_l y_p x_p y_l lat es one_es = .ok f) : Q4Sane f := by
  unfold factors_from_derivatives at h
  have hc : |-(Num.atan2 x_p y_p : ℝ)| ≤ Real.pi := by
    show |-(Num.atan2 x_p y_p)| ≤ Real.pi
    rw [abs_neg]; exact Complex.abs_arg_le_pi _
  split at h
  · exact q4_tail _ _ _ _ _ _ _ _ _ f h hc
  · exact q4_tail _ _ _ _ _ _ _ _ _ f h hc

theorem q4_metres (op : Gen.engine.Operation ℝ) (lon lat m : ℝ) (f : Factors ℝ) (h : op.factors_in_metres lon lat m = .ok f) : Q4Sane f := by
  unfold Gen.engine.Operation.factors_in_metres at h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  exact q4_derivatives _ _ _ _ _ _ _ f h

/-- All the factors an operation gives are sound: see `Q4Sane`. -/
theorem q4_operation_factors (op : Gen.engine.Operation ℝ) (lon lat : ℝ) (f : Factors ℝ) (h : op.factors lon lat = .ok f) : Q4Sane f := by
  unfold Gen.engine.Operation.factors at h
  split at h
  · unfold unit_factors at h
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    dsimp only at h
    split at h
    all_goals
      obtain ⟨_, _, h⟩ := bind_eq_ok h
      exact q4_derivatives _ _ _ _ _ _ _ f h
  · exact q4_metres _ _ _ _ _ h

theorem q4_deep (n : ℕ) : ∀ (crs : Gen.iso19111.model.Crs ℝ) (lon lat : ℝ) (f : Factors ℝ), crs_factors_of.deep n crs lon lat = .ok f → Q4Sane f := by
  induction n with
  | zero => intro _ _ _ _ h; cases h
  | succ n ih =>
    intro crs lon lat f h
    change crs_factors_of.once (crs_factors_of.deep n) crs lon lat = .ok f at h
    unfold crs_factors_of.once at h
    cases crs with
    | Compound c =>
      obtain ⟨first, h1, h⟩ := bind_eq_ok h
      exact ih _ _ _ _ h
    | Projected p =>
      obtain ⟨_, _, h⟩ := bind_eq_ok h
      obtain ⟨op, _, h⟩ := bind_eq_ok h
      exact q4_operation_factors op _ _ _ (q4_of_mapError h)
    | DerivedProjected p =>
      obtain ⟨_, _, h⟩ := bind_eq_ok h
      obtain ⟨op, _, h⟩ := bind_eq_ok h
      exact q4_metres op _ _ _ _ (q4_of_mapError h)
    | _ => cases h

/-- So are all the factors given for a CRS, read as an object or as a text. -/
theorem q4_crs_factors_sane (crs : Gen.iso19111.model.Crs ℝ) (text : String) (lon lat : ℝ) (f : Factors ℝ)
    (h : crs_factors_of crs lon lat = .ok f ∨ crs_factors text lon lat = .ok f) : Q4Sane f := by
  rcases h with h | h
  · exact q4_deep (Rs.loopFuel + 1) crs lon lat f h
  · unfold crs_factors at h
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨c, _, h⟩ := bind_eq_ok h
    exact q4_deep (Rs.loopFuel + 1) c lon lat f h

end ProjModel.Q4Tissot
