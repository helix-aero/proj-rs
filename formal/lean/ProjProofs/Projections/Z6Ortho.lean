import ProjProofs.Projections.PaOrthoEll
import ProjProofs.Projections.X3Views
import ProjProofs.Projections.Z4Azimuthal
import ProjProofs.Projections.Z6OrthoOblique

/-! # `ortho` on an ellipsoid, from its parameters, there and back, for every longitude -/

set_option linter.all false
set_option linter.deprecated false
set_option maxHeartbeats 1000000

namespace ProjModel.Gen.projections

open Real LemmasB LotC

/-- What `build` stores on an ellipsoid. -/
theorem z6_ortho_build (params : Gen.engine.Params) (f : Gen.engine.Frame ℝ) (st : Gen.engine.Step ℝ)
    (hf : Gen.engine.Frame.from_params params = .ok f) (hb : ortho.build params f = .ok st) (hes : 0 < f.earth.es) :
    ∃ o : ortho.Ortho ℝ, st = Gen.engine.classic_step f (ortho.Ortho.toKernel o) ∧ o.PaEll ∧ o.sinph0 = sin f.phi0 ∧ o.cosph0 = cos f.phi0 ∧
      o.es = f.earth.es ∧ o.nu0 = 1 / √(1 - f.earth.es * sin f.phi0 * sin f.phi0) ∧ o.y_scale = √(1 - o.es * o.cosph0 * o.cosph0) ∧
      o.mode = (if |(|f.phi0| - π / 2)| ≤ 1e-10 then (if f.phi0 < 0 then ortho.Mode.South else ortho.Mode.North)
        else if 1e-10 < |f.phi0| then ortho.Mode.Oblique else ortho.Mode.Equator) := by
  obtain ⟨hk, hp, e0, e1, hee⟩ := z3_frame_facts params f hf
  obtain ⟨a, ha⟩ : ∃ a, Gen.engine.Params.radians (α := ℝ) params "alpha" = .ok a := by
    cases h : Gen.engine.Params.radians (α := ℝ) params "alpha" with
    | ok a => exact ⟨a, rfl⟩
    | error e => unfold ortho.build at hb; simp only [h, bind, Except.bind] at hb; cases hb
  have el : decide ((Gen.ellipsoid.Ellipsoid.es' f.earth) > (0.0 : ℝ)) = true :=
    decide_eq_true (by show (0.0 : ℝ) < f.earth.es; rw [show (0.0 : ℝ) = 0 by norm_num]; exact hes)
  unfold ortho.build at hb
  simp only [ha, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at hb
  subst hb
  have es1 : f.earth.es < 1 := by rw [hee]; nlinarith
  refine ⟨_, rfl, ⟨el, hes.le, es1, ?_, ne_of_gt hk, sin_sq_add_cos_sq _, ?_⟩, rfl, rfl, rfl, ?_, ?_, ?_⟩
  · show (1.0 : ℝ) - f.earth.es = 1 - f.earth.es
    norm_num
  · show f.earth.es * _ * sin f.phi0 * cos f.phi0 = f.earth.es * _ * sin f.phi0 * cos f.phi0
    rfl
  · dsimp only
    rw [if_pos el]
    show (1.0 : ℝ) / √((1.0 : ℝ) - f.earth.es * sin f.phi0 * sin f.phi0) = _
    rw [show (1.0 : ℝ) = 1 by norm_num]
  · show √((1.0 : ℝ) - f.earth.es * cos f.phi0 * cos f.phi0) = √(1 - f.earth.es * cos f.phi0 * cos f.phi0)
    rw [show (1.0 : ℝ) = 1 by norm_num]
  · dsimp only
    num_goal
    simp only [ortho.EPS10, show (1.0e-10 : ℝ) = 1e-10 by norm_num, fracPi2_real, show (0.0 : ℝ) = 0 by norm_num]

private theorem turned (o : ortho.Ortho ℝ) (phi l : ℝ) (i : ℤ) :
    (ortho.Ortho.toKernel o).forward (l + i * (2 * π)) phi = (ortho.Ortho.toKernel o).forward l phi := by
  show ortho.Ortho.forward o _ _ = ortho.Ortho.forward o _ _
  unfold ortho.Ortho.forward ortho.Ortho.sphere_forward
  simp only [num_sin, num_cos, cos_add_int_mul_two_pi, sin_add_int_mul_two_pi]

/-- `+proj=ortho +lat_0=90` on an ellipsoid, any `+alpha` and `+k_0`: every place from the equator to the pole comes back exactly, the pole itself and a ring
of `1e-15` in the square of the radius next to the equator left out. -/
theorem z6_ortho_north (params : Gen.engine.Params) (f : Gen.engine.Frame ℝ) (st : Gen.engine.Step ℝ)
    (hf : Gen.engine.Frame.from_params params = .ok f) (hb : ortho.build params f = .ok st) (hes : 0 < f.earth.es) (hg : f.geoc = false)
    (h0 : f.phi0 = π / 2) (c d : Gen.engine.Coord ℝ) (hy0 : 0 ≤ c.y) (hy : c.y < π / 2) (hl : Z4Half f c.x)
    (rim : (1 / √(1 - f.earth.es * sin c.y * sin c.y) * cos c.y) ^ 2 < 1 - 1e-15) (ok : st.forward c = .ok d) :
    Z3Comes st f c d c.y := by
  obtain ⟨o, rfl, el, s, k, e, -, -, m⟩ := z6_ortho_build params f st hf hb hes
  have n1 : |(|f.phi0| - π / 2)| ≤ 1e-10 := by
    rw [h0, abs_of_pos (by positivity : (0 : ℝ) < π / 2), sub_self, abs_zero]; norm_num
  rw [if_pos n1, if_neg (by rw [h0]; exact not_lt.mpr (by positivity))] at m
  rw [h0, sin_pi_div_two] at s
  rw [h0, cos_pi_div_two] at k
  refine z3_full_turns params f hf hg _ c d c.y (abs_le.mpr ⟨by linarith [pi_pos], hy.le⟩) hl (fun l i => turned o c.y l i) ok
    fun l x y hi h1 h2 hF ex ey => ?_
  exact ortho.Ortho.pa_ell_north_round_trip o el m s k l c.y x y h1 h2 hy0 hy (by rw [e]; exact rim) hF

/-- `+proj=ortho +lat_0=-90` on an ellipsoid: the same from the equator to the south pole. -/
theorem z6_ortho_south (params : Gen.engine.Params) (f : Gen.engine.Frame ℝ) (st : Gen.engine.Step ℝ)
    (hf : Gen.engine.Frame.from_params params = .ok f) (hb : ortho.build params f = .ok st) (hes : 0 < f.earth.es) (hg : f.geoc = false)
    (h0 : f.phi0 = -(π / 2)) (c d : Gen.engine.Coord ℝ) (hy0 : c.y ≤ 0) (hy : -(π / 2) < c.y) (hl : Z4Half f c.x)
    (rim : (1 / √(1 - f.earth.es * sin c.y * sin c.y) * cos c.y) ^ 2 < 1 - 1e-15) (ok : st.forward c = .ok d) :
    Z3Comes st f c d c.y := by
  obtain ⟨o, rfl, el, s, k, e, -, -, m⟩ := z6_ortho_build params f st hf hb hes
  have n1 : |(|f.phi0| - π / 2)| ≤ 1e-10 := by
    rw [h0, abs_neg, abs_of_pos (by positivity : (0 : ℝ) < π / 2), sub_self, abs_zero]; norm_num
  rw [if_pos n1, if_pos (by rw [h0]; exact neg_neg_of_pos (by positivity))] at m
  rw [h0, sin_neg, sin_pi_div_two] at s
  rw [h0, cos_neg, cos_pi_div_two] at k
  refine z3_full_turns params f hf hg _ c d c.y (abs_le.mpr ⟨hy.le, by linarith [pi_pos]⟩) hl (fun l i => turned o c.y l i) ok
    fun l x y hi h1 h2 hF ex ey => ?_
  exact ortho.Ortho.pa_ell_south_round_trip o el m s k l c.y x y h1 h2 hy0 hy (by rw [e]; exact rim) hF

/-- `+proj=ortho +lat_0=0` on an ellipsoid: every place of the visible half comes back exactly, but within `1e-11` in the square of the sine of the
poles, and within `1e-15` in the sine of the longitude of the limb. -/
theorem z6_ortho_equator (params : Gen.engine.Params) (f : Gen.engine.Frame ℝ) (st : Gen.engine.Step ℝ)
    (hf : Gen.engine.Frame.from_params params = .ok f) (hb : ortho.build params f = .ok st) (hes : 0 < f.earth.es) (hg : f.geoc = false)
    (h0 : f.phi0 = 0) (c d : Gen.engine.Coord ℝ) (hy : |c.y| ≤ π / 2) (hl : Z4Half f c.x) (pole : sin c.y ^ 2 ≤ 1 - 1e-11)
    (see : 0 ≤ cos (z3_lam f c.x)) (limb : |sin (z3_lam f c.x)| ≤ 1 - 1e-15) (ok : st.forward c = .ok d) : Z3Comes st f c d c.y := by
  obtain ⟨o, rfl, el, s, k, e, -, -, m⟩ := z6_ortho_build params f st hf hb hes
  have n1 : ¬ |(|f.phi0| - π / 2)| ≤ 1e-10 := by
    rw [h0, abs_zero, zero_sub, abs_neg, abs_of_pos (by positivity : (0 : ℝ) < π / 2)]
    have := pi_gt_three
    norm_num; linarith
  rw [if_neg n1, if_neg (by rw [h0, abs_zero]; norm_num)] at m
  rw [h0, sin_zero] at s
  rw [h0, cos_zero] at k
  refine z3_full_turns params f hf hg _ c d c.y hy hl (fun l i => turned o c.y l i) ok fun l x y hi h1 h2 hF ex ey => ?_
  obtain ⟨i, hi⟩ := hi
  rw [← cos_add_int_mul_two_pi _ i, ← hi] at see
  rw [← sin_add_int_mul_two_pi _ i, ← hi] at limb
  refine ortho.Ortho.pa_ell_equator_round_trip o el m s k l c.y x y ?_ hy pole limb hF
  rw [abs_le]
  constructor
  · by_contra n
    have : cos l < 0 := by
      rw [← cos_neg]
      exact cos_neg_of_pi_div_two_lt_of_lt (by linarith) (by linarith [pi_pos])
    linarith
  · by_contra n
    have : cos l < 0 := cos_neg_of_pi_div_two_lt_of_lt (by linarith) (by linarith [pi_pos])
    linarith

/-- `+proj=ortho` on an ellipsoid, oblique aspect, any `+alpha`, `+k_0`, `+lon_0`, `+pm`, `+lon_wrap`, with or without `+over`: every place of the half that
is seen, its edge included, is drawn and comes back exactly. A pole comes back with the longitude of the meridian of origin. -/
theorem z6_ortho_oblique (params : Gen.engine.Params) (f : Gen.engine.Frame ℝ) (st : Gen.engine.Step ℝ)
    (hf : Gen.engine.Frame.from_params params = .ok f) (hb : ortho.build params f = .ok st) (hes : 0 < f.earth.es) (hg : f.geoc = false)
    (ob1 : 1e-10 < |f.phi0|) (ob2 : 1e-10 < |(|f.phi0| - π / 2)|) (c d : Gen.engine.Coord ℝ) (hy : |c.y| < π / 2) (hl : Z4Half f c.x)
    (see : 0 ≤ sin f.phi0 * sin c.y + cos f.phi0 * cos c.y * cos (z3_lam f c.x)) (ok : st.forward c = .ok d) : Z3Comes st f c d c.y := by
  obtain ⟨o, rfl, el, s, k, e, -, w, m⟩ := z6_ortho_build params f st hf hb hes
  rw [if_neg (not_le.mpr ob2), if_pos ob1] at m
  refine z3_full_turns params f hf hg _ c d c.y hy.le hl (fun l i => turned o c.y l i) ok fun l x y hi h1 h2 hF ex ey => ?_
  obtain ⟨i, hi⟩ := hi
  rw [← cos_add_int_mul_two_pi (z3_lam f c.x) i, ← hi, ← s, ← k] at see
  have back := ortho.Ortho.z6_oblique_round_trip o el m (by rw [s, k]; exact sin_sq_add_cos_sq _) w l c.y x y h1 h2 hy.le see hF
  rw [if_pos hy] at back
  exact back

end ProjModel.Gen.projections
