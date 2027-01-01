import ProjProofs.LemmasB
import ProjModel.Gen.projections.eqdc.s02
import ProjModel.Gen.projections.bonne.s01
import ProjModel.Gen.projections.more.s01
import ProjModel.Gen.projections.more.s02
import ProjModel.Gen.projections.sphere2.s01
import ProjModel.Gen.projections.sphere2.s02

/-! # `eqdc`, `bonne`, `poly`, `sinu`: parallels drawn at their true length -/

namespace ProjModel.X3Scale

noncomputable section

open Real LemmasB ProjModel.Gen.projections

/-- The radius of the parallel of latitude `phi`, on the ellipsoid of half-axis `1`. -/
def parallelRadius (es phi : ℝ) : ℝ := cos phi / √(1 - es * sin phi ^ 2)

/-- The parallel of latitude `phi` is drawn at its true length: at every longitude, the drawn point moves on the map as
fast as the place moves on the ellipsoid. -/
def TrueParallel (es : ℝ) (draw : ℝ → ℝ → Except Gen.engine.TransformError (ℝ × ℝ)) (phi : ℝ) : Prop :=
  ∃ X : ℝ → ℝ × ℝ, (∀ lam, draw lam phi = .ok (X lam)) ∧
    ∀ lam, ∃ v : ℝ × ℝ, HasDerivAt X v lam ∧ √(v.1 ^ 2 + v.2 ^ 2) = |parallelRadius es phi|

/-- An arc of radius `r`, swept at the angular rate `w`. -/
theorem x3_s_arc (r w y0 lam : ℝ) : HasDerivAt (fun l => (r * sin (l * w), y0 - r * cos (l * w)))
    (r * (cos (lam * w) * w), r * (sin (lam * w) * w)) lam := by
  have h : HasDerivAt (fun l : ℝ => l * w) w lam := by simpa using (hasDerivAt_id lam).mul_const w
  exact (h.sin.const_mul r).prodMk (((h.cos.const_mul r).const_sub y0).congr_deriv (by ring))

theorem x3_s_arc_speed (r w t : ℝ) : √((r * (cos t * w)) ^ 2 + (r * (sin t * w)) ^ 2) = |r * w| := by
  rw [show (r * (cos t * w)) ^ 2 + (r * (sin t * w)) ^ 2 = (r * w) ^ 2 by
    linear_combination (r * w) ^ 2 * sin_sq_add_cos_sq t, sqrt_sq_eq_abs]

theorem x3_s_true (es phi r w y0 : ℝ) (draw : ℝ → ℝ → Except Gen.engine.TransformError (ℝ × ℝ))
    (h : ∀ lam, draw lam phi = .ok (r * sin (lam * w), y0 - r * cos (lam * w))) (hr : r * w = parallelRadius es phi) :
    TrueParallel es draw phi :=
  ⟨_, h, fun lam => ⟨_, x3_s_arc r w y0 lam, by simp only; rw [x3_s_arc_speed, hr]⟩⟩

/-! ## `eqdc` -/

theorem x3_s_eqdc (o : eqdc.Eqdc ℝ) (es phi y : ℝ)
    (hy : y = match o.meridian with | some m => m.forward phi | none => phi)
    (h : (o.c - y) * o.n = parallelRadius es phi) : TrueParallel es o.forward phi := by
  refine x3_s_true es phi (o.c - y) o.n o.rho0 _ (fun lam => ?_) h
  unfold eqdc.Eqdc.forward
  cases hm : o.meridian <;> simp only [hm] at hy ⊢ <;> num_goal <;> rw [hy]

/-- `eqdc`, ellipsoid or sphere: whatever is built from the parameters draws the parallel `lat_1` at its true length, and
the parallel `lat_2` too when it is at `1e-10` radian or more from `lat_1`. -/
theorem x3_eqdc_standard_parallels (params : Gen.engine.Params) (frame : Gen.engine.Frame ℝ) (step : Gen.engine.Step ℝ)
    (h0 : 0 ≤ frame.earth.es) (l1 l2 : Option ℝ)
    (r1 : Gen.engine.Params.radians params "lat_1" = .ok l1) (r2 : Gen.engine.Params.radians params "lat_2" = .ok l2)
    (hb : eqdc.build params frame = .ok step) :
    ∃ o : eqdc.Eqdc ℝ, step = Gen.engine.classic_step frame o.toKernel ∧
      TrueParallel frame.earth.es o.forward (l1.getD 0) ∧
      (1.0e-10 ≤ |l1.getD 0 - l2.getD 0| → TrueParallel frame.earth.es o.forward (l2.getD 0)) := by
  unfold eqdc.build at hb
  simp only [r1, r2, eqdc.EPS10, Gen.ellipsoid.Ellipsoid.es', Gen.projmath.msfn] at hb
  num_at hb
  generalize l1.getD 0 = p1 at *
  generalize l2.getD 0 = p2 at *
  have rad : ∀ p : ℝ, cos p / √(1 - frame.earth.es * sin p * sin p) = parallelRadius frame.earth.es p := by
    intro p; unfold parallelRadius; rw [show frame.earth.es * sin p * sin p = frame.earth.es * sin p ^ 2 by ring]
  simp only [rad] at hb
  split at hb
  · cases hb
  rename_i c1
  split at hb
  · cases hb
  split at hb
  · cases hb
  rename_i c3
  have tangent : ¬ 1.0e-10 ≤ |p1 - p2| → sin p1 ≠ 0 := by
    intro hc hz
    have hp : p1 = 0 := by
      have a := abs_le.mp (not_lt.mp c1)
      exact (sin_eq_zero_iff_of_lt_of_lt (by linarith [pi_pos]) (by linarith [pi_pos])).mp hz
    rw [hp, zero_add] at c3
    rw [hp, zero_sub, abs_neg] at hc
    exact c3 (not_le.mp hc)
  by_cases he : 0 < frame.earth.es
  · simp only [he, decide_true, ite_true] at hb
    by_cases hc : 1.0e-10 ≤ |p1 - p2|
    · simp only [hc, decide_true, ite_true] at hb
      split at hb
      · cases hb
      rename_i c4
      split at hb
      · cases hb
      rename_i c5
      simp only [Except.ok.injEq] at hb
      refine ⟨_, hb.symm, x3_s_eqdc _ _ _ _ rfl ?_, fun _ => x3_s_eqdc _ _ _ _ rfl ?_⟩
      · simp only; rw [add_sub_cancel_left, div_mul_cancel₀ _ c5]
      · simp only
        have c6 := sub_ne_zero.mpr (Ne.symm c4)
        generalize Gen.projmath.Meridian.forward _ p1 = y1 at *
        generalize Gen.projmath.Meridian.forward _ p2 = y2 at *
        rw [show (y1 + parallelRadius frame.earth.es p1 / ((parallelRadius frame.earth.es p1 - parallelRadius frame.earth.es p2) /
          (y2 - y1)) - y2) * ((parallelRadius frame.earth.es p1 - parallelRadius frame.earth.es p2) / (y2 - y1)) =
          (y1 - y2) * ((parallelRadius frame.earth.es p1 - parallelRadius frame.earth.es p2) / (y2 - y1)) +
          parallelRadius frame.earth.es p1 / ((parallelRadius frame.earth.es p1 - parallelRadius frame.earth.es p2) /
          (y2 - y1)) * ((parallelRadius frame.earth.es p1 - parallelRadius frame.earth.es p2) / (y2 - y1)) by ring,
          div_mul_cancel₀ _ c5]
        field_simp; ring
    · simp only [hc, decide_false, Bool.false_eq_true, ite_false, Except.ok.injEq] at hb
      have := tangent hc
      refine ⟨_, hb.symm, x3_s_eqdc _ _ _ _ rfl ?_, fun h => absurd h hc⟩
      simp only; field_simp; ring
  · have hz : frame.earth.es = 0 := le_antisymm (not_lt.mp he) h0
    have one : ∀ p : ℝ, parallelRadius 0 p = cos p := by intro p; simp [parallelRadius]
    simp only [he, decide_false, Bool.false_eq_true, ite_false] at hb
    by_cases hc : 1.0e-10 ≤ |p1 - p2|
    · simp only [hc, decide_true, ite_true] at hb
      split at hb
      · cases hb
      rename_i c5
      simp only [Except.ok.injEq] at hb
      rw [hz]
      refine ⟨_, hb.symm, x3_s_eqdc _ _ _ _ rfl ?_, fun _ => x3_s_eqdc _ _ _ _ rfl ?_⟩
      · rw [one]; simp only; rw [add_sub_cancel_left, div_mul_cancel₀ _ c5]
      · rw [one]; simp only
        have c6 : p2 - p1 ≠ 0 := by
          intro h; apply c5; rw [h, div_zero]
        rw [show (p1 + cos p1 / ((cos p1 - cos p2) / (p2 - p1)) - p2) * ((cos p1 - cos p2) / (p2 - p1)) =
          (p1 - p2) * ((cos p1 - cos p2) / (p2 - p1)) + cos p1 / ((cos p1 - cos p2) / (p2 - p1)) *
          ((cos p1 - cos p2) / (p2 - p1)) by ring, div_mul_cancel₀ _ c5]
        field_simp; ring
    · simp only [hc, decide_false, Bool.false_eq_true, ite_false] at hb
      split at hb
      · cases hb
      rename_i c5
      simp only [Except.ok.injEq] at hb
      rw [hz]
      refine ⟨_, hb.symm, x3_s_eqdc _ _ _ _ rfl ?_, fun h => absurd h hc⟩
      rw [one]; simp only; field_simp; ring

/-! ## `bonne` -/

def bonneRadius (o : bonne.Bonne ℝ) (phi : ℝ) : ℝ :=
  match o.meridian with
  | some m => o.am1 + o.m1 - m.forward phi
  | none => o.am1 + o.phi1 - phi

/-- `bonne`, ellipsoid (`meridian` stored) and sphere: every parallel is drawn at its true length, but one that would be
drawn within `1e-10` of the centre of the arcs. -/
theorem x3_bonne_parallels (o : bonne.Bonne ℝ) (phi : ℝ) (hs : o.meridian = none → o.es = 0)
    (away : 1.0e-10 < |bonneRadius o phi|) : TrueParallel o.es o.forward phi := by
  have hne : bonneRadius o phi ≠ 0 := by
    intro h; rw [h, abs_zero] at away; norm_num at away
  refine x3_s_true o.es phi (bonneRadius o phi) (parallelRadius o.es phi / bonneRadius o phi) o.am1 _ (fun lam => ?_)
    (by field_simp)
  unfold bonne.Bonne.forward bonne.EPS10
  unfold bonneRadius at *
  cases hm : o.meridian with
  | none =>
    simp only [hm] at away hne ⊢
    num_goal
    rw [ite_eq_right (not_le.mpr away)]
    simp only [Option.isSome_none, Bool.false_eq_true, ite_false, parallelRadius, hs hm, zero_mul, sub_zero, sqrt_one,
      div_one, mul_div_assoc]
  | some m =>
    simp only [hm] at away hne ⊢
    num_goal
    rw [ite_eq_right (not_le.mpr away)]
    simp only [Option.isSome_some, ite_true, parallelRadius]
    rw [show o.es * sin phi * sin phi = o.es * sin phi ^ 2 by ring,
      show cos phi * lam / ((o.am1 + o.m1 - m.forward phi) * √(1 - o.es * sin phi ^ 2)) =
        lam * (cos phi / √(1 - o.es * sin phi ^ 2) / (o.am1 + o.m1 - m.forward phi)) by
          rw [div_div, mul_comm (√_), ← mul_div_assoc, mul_comm lam]]

/-! ## `poly` -/

/-- `poly`, ellipsoid (`meridian` stored) and sphere: every parallel is drawn at its true length, the equator included;
left out, the latitudes within `1e-10` radian of the equator or of a pole. -/
theorem x3_poly_parallels (o : more.Poly ℝ) (phi : ℝ) (hs : o.meridian = none → o.es = 0)
    (hp : phi = 0 ∨ (1.0e-10 < |phi| ∧ |phi| < π / 2 ∧ 1.0e-10 < |cos phi|)) : TrueParallel o.es o.forward phi := by
  rcases hp with rfl | ⟨p1, p2, p3⟩
  · refine ⟨fun l => (l, match o.meridian with | some _ => -o.ml0 | none => o.ml0), fun lam => ?_,
      fun lam => ⟨(1, 0), (hasDerivAt_id lam).prodMk (hasDerivAt_const _ _), by simp [parallelRadius]⟩⟩
    unfold more.Poly.forward
    have : (0 : ℝ) ≤ 1.0e-10 := by norm_num
    cases hm : o.meridian <;> simp only <;> num_goal <;> rw [abs_zero, ite_eq_left this]
  · have hsin : sin phi ≠ 0 := by
      intro h
      have a := abs_lt.mp p2
      rw [(sin_eq_zero_iff_of_lt_of_lt (by linarith [pi_pos]) (by linarith [pi_pos])).mp h, abs_zero] at p1
      norm_num at p1
    have hcos : cos phi ≠ 0 := (cos_pos' p2).ne'
    refine x3_s_true o.es phi (parallelRadius o.es phi / sin phi) (sin phi) ((match o.meridian with
      | some m => m.forward phi - o.ml0
      | none => phi - o.phi0) + parallelRadius o.es phi / sin phi) _ (fun lam => ?_) (by field_simp)
    unfold more.Poly.forward Gen.projmath.msfn
    cases hm : o.meridian with
    | none =>
      simp only
      num_goal
      rw [ite_eq_right (not_le.mpr p1)]
      simp only [parallelRadius, hs hm, zero_mul, sub_zero, sqrt_one, div_one, tan_eq_sin_div_cos, one_div_div]
      congr 2 <;> ring
    | some m =>
      simp only
      num_goal
      rw [ite_eq_right (not_le.mpr p1), ite_eq_left p3]
      simp only [parallelRadius]
      rw [show o.es * sin phi * sin phi = o.es * sin phi ^ 2 by ring]
      congr 2; ring

/-! ## `sinu` -/

/-- `sinu`, ellipsoid and sphere: every parallel is a straight line, drawn at its true length. -/
theorem x3_sinu_parallels (o : sphere2.GnSinu ℝ) (es phi : ℝ)
    (hk : (∃ m, o.kind = .Ellipsoid es m) ∨ (es = 0 ∧ o.kind = .Sphere 0 1 1 1)) : TrueParallel es o.forward phi := by
  have line : ∀ y : ℝ, (∀ lam, o.forward lam phi = .ok (lam * parallelRadius es phi, y)) → TrueParallel es o.forward phi := by
    intro y h
    refine ⟨_, h, fun lam => ⟨(parallelRadius es phi, 0), ?_, by simp [sqrt_sq_eq_abs]⟩⟩
    exact HasDerivAt.prodMk (by simpa using (hasDerivAt_id lam).mul_const (parallelRadius es phi)) (hasDerivAt_const _ _)
  rcases hk with ⟨m, hk⟩ | ⟨rfl, hk⟩
  · refine line (m.forward phi) fun lam => ?_
    unfold sphere2.GnSinu.forward
    simp only [hk]
    num_goal
    rw [parallelRadius, mul_div_assoc, show es * sin phi * sin phi = es * sin phi ^ 2 by ring]
  · refine line phi fun lam => ?_
    unfold sphere2.GnSinu.forward
    simp only [hk]
    num_goal
    simp [parallelRadius]

end

end ProjModel.X3Scale
