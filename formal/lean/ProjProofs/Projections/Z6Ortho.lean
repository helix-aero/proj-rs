import ProjProofs.Projections.PaOrthoEll
import ProjProofs.Projections.X3Views
import ProjProofs.Projections.Z4Azimuthal
import ProjProofs.Projections.Z6Answer
import ProjProofs.Projections.Z6OrthoBound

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
      o.es = f.earth.es ∧ o.nu0 = 1 / √(1 - f.earth.es * sin f.phi0 * sin f.phi0) ∧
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
  refine ⟨_, rfl, ⟨el, hes.le, es1, ?_, ne_of_gt hk, sin_sq_add_cos_sq _, ?_⟩, rfl, rfl, rfl, ?_, ?_⟩
  · show (1.0 : ℝ) - f.earth.es = 1 - f.earth.es
    norm_num
  · show f.earth.es * _ * sin f.phi0 * cos f.phi0 = f.earth.es * _ * sin f.phi0 * cos f.phi0
    rfl
  · dsimp only
    rw [if_pos el]
    show (1.0 : ℝ) / √((1.0 : ℝ) - f.earth.es * sin f.phi0 * sin f.phi0) = _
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
  obtain ⟨o, rfl, el, s, k, e, -, m⟩ := z6_ortho_build params f st hf hb hes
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
  obtain ⟨o, rfl, el, s, k, e, -, m⟩ := z6_ortho_build params f st hf hb hes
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
  obtain ⟨o, rfl, el, s, k, e, -, m⟩ := z6_ortho_build params f st hf hb hes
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

/-- `+proj=ortho` on an ellipsoid, `0 < es ≤ 1/10`, oblique aspect, any `+alpha`, `+k_0`, `+lon_0`, `+pm`, `+lon_wrap`, with or without `+over`: a place that
is drawn and for which the way back answers comes back at most `1e-11 √(1 + 1 / k²)` half-axes away in a straight line, when the two places see the observer
at a height above their horizon of sine `k` or more; the height and the time come back exactly. For `k = 0.01`, 6 mm on the Earth. -/
theorem z6_ortho_oblique (params : Gen.engine.Params) (f : Gen.engine.Frame ℝ) (st : Gen.engine.Step ℝ)
    (hf : Gen.engine.Frame.from_params params = .ok f) (hb : ortho.build params f = .ok st) (hes : 0 < f.earth.es) (h10 : f.earth.es ≤ 1 / 10)
    (hg : f.geoc = false) (ob1 : 1e-10 < |f.phi0|) (ob2 : 1e-10 < |(|f.phi0| - π / 2)|) (c d e : Gen.engine.Coord ℝ) (hy : |c.y| ≤ π / 2)
    (k : ℝ) (k0 : 0 < k) (s1 : k ≤ sin f.phi0 * sin c.y + cos f.phi0 * cos c.y * cos (c.x - f.from_greenwich - f.lam0))
    (s2 : k ≤ sin f.phi0 * sin e.y + cos f.phi0 * cos e.y * cos (e.x - f.from_greenwich - f.lam0))
    (ok : st.forward c = .ok d) (back : st.inverse d = .ok e) :
    ortho.z6Gap f.earth.es c.x c.y e.x e.y ≤ (1e-11) ^ 2 * (1 + 1 / k ^ 2) ∧ e.z = c.z ∧ e.t = c.t ∧
      (f.over = false → |e.x| < π + 1.0e-12) := by
  obtain ⟨v, -, -, -, hu, hv, -, -, hr⟩ := Gen.engine.Frame.from_params_sound params f hf
  obtain ⟨o, rfl, el, s, k', e', -, m⟩ := z6_ortho_build params f st hf hb hes
  rw [if_neg (not_le.mpr ob2), if_pos ob1] at m
  obtain ⟨x, y, lam', t, hF, hI, hz, ht, hl, -, hw⟩ := z6_answer f (by rw [mul_comm]; exact v.ra) hu hv hr hg _ c d e hy ok back
  refine ⟨?_, hz, ht, hw⟩
  obtain ⟨j, hj⟩ := z6_lam_turns f c.x
  have one : o.sinph0 ^ 2 + o.cosph0 ^ 2 = 1 := by rw [s, k']; exact sin_sq_add_cos_sq _
  have drawn := (ortho.Ortho.z6_forward o el.ellips _ _ x y hF).1
  have stop := ortho.Ortho.z6_stop o el.ellips m x y lam' e.y hI
  have un := o.pa_unrotate el.k0 el.alpha (o.z6X (z3_lam f c.x) c.y) (o.z6Y (z3_lam f c.x) c.y)
  rw [← drawn] at un
  have un' : ortho.Ortho.rotate_inv o x y = (o.z6X (z3_lam f c.x) c.y, o.z6Y (z3_lam f c.x) c.y) := un
  rw [un'] at stop
  obtain ⟨n1, n2⟩ := ortho.Ortho.z6_near o el.es0 (by rw [e']; exact h10) one _ _ _ _ stop
  have turn : ∀ (a : ℝ) (i : ℤ), cos (a + 2 * π * i) = cos a := by
    intro a i; rw [show a + 2 * π * i = a + i * (2 * π) by ring, cos_add_int_mul_two_pi]
  have c1 : cos (z3_lam f c.x) = cos (c.x - f.from_greenwich - f.lam0) := by rw [hj, turn]
  have c2 : cos lam' = cos (e.x - f.from_greenwich - f.lam0) := by
    rw [show lam' = e.x - f.from_greenwich - f.lam0 + 2 * π * ((j - t : ℤ) : ℝ) by push_cast; linarith, turn]
  have c3 : cos (lam' - z3_lam f c.x) = cos (e.x - c.x) := by
    rw [← hl, show e.x - (c.x + 2 * π * t) = e.x - c.x + 2 * π * ((-t : ℤ) : ℝ) by push_cast; ring, turn]
  have near := ortho.Ortho.z6_apart o el.es0 (by rw [e']; exact h10) one (z3_lam f c.x) c.y lam' e.y 1e-11 k (by norm_num) k0
    (by unfold ortho.Ortho.z6Sky; rw [s, k', c1]; exact s1) (by unfold ortho.Ortho.z6Sky; rw [s, k', c2]; exact s2) (by
      have a1 := sq_le_sq' (abs_le.mp n1).1 (abs_le.mp n1).2
      have a2 := sq_le_sq' (abs_le.mp n2).1 (abs_le.mp n2).2
      norm_num at a1 a2 ⊢
      linarith)
  unfold ortho.z6Gap at near ⊢
  rw [c3, e'] at near
  exact near

end ProjModel.Gen.projections
