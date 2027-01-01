import ProjProofs.Core.Infinite
import ProjProofs.Core.Z2WrapFrame
import ProjProofs.Core.ChainUtm

/-! # Degrees, any `+lon_wrap`, then `utm`: there and back, with its bound -/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false

namespace ProjModel

open LotC Real Gen Gen.engine Gen.engine.plan Gen.projections.conversions

/-- Any projection whose kernel finds a point `(lam', phi')` for `(lam, phi)`: the step adds nothing to that error but whole turns of the
longitude, none with `+over`. -/
theorem z2_wrap_projection_near (f : Frame ℝ) (K : Kernel ℝ) (ha : f.earth.a' * f.earth.ra' = 1) (hu : f.fr_meter * f.to_meter = 1)
    (hv : f.vfr_meter * f.vto_meter = 1) (hr : f.prepare = .Run) (hg : f.geoc = false) (c : Coord ℝ) (lam X Y lam' phi' : ℝ)
    (hp : prepare_forward f c.x c.y = .ok (lam, c.y)) (kf : K.forward lam c.y = .ok (X, Y)) (ki : K.inverse X Y = .ok (lam', phi')) :
    ∃ q, ∃ j : ℤ, (Classic.new f K).forward c = .ok q ∧
      (Classic.new f K).inverse q = .ok ⟨c.x + (lam' - lam) + 2 * π * j, phi', c.z, c.t⟩ ∧ (f.over = true → j = 0) ∧
      (f.over = false → |c.x + (lam' - lam) + 2 * π * j| < π + 1.0e-12) := by
  obtain ⟨-, ⟨k, hk, k0⟩, -, -⟩ := z2_wrap_enter f c.x c.y lam c.y hr hp
  obtain ⟨j, hj, j1, j2⟩ := z2_wrap_leave f (c.x + (lam' - lam)) phi' k
  rw [show c.x + (lam' - lam) - f.from_greenwich - f.lam0 + 2 * π * k = lam' by rw [hk]; ring] at hj
  have hu' : f.to_meter * f.fr_meter = 1 := by rw [mul_comm]; exact hu
  have hv' : f.vto_meter * f.vfr_meter = 1 := by rw [mul_comm]; exact hv
  have cancel : ∀ v off : ℝ, (f.to_meter * (f.fr_meter * (f.earth.a' * v + off)) - off) * f.earth.ra' = v := by
    intro v off
    rw [← mul_assoc, hu', one_mul, add_sub_cancel_right, mul_comm, ← mul_assoc, mul_comm f.earth.ra', ha, one_mul]
  have hz : f.vto_meter * (f.vfr_meter * (c.z + f.z0)) - f.z0 = c.z := by
    rw [← mul_assoc, hv', one_mul, add_sub_cancel_right]
  refine ⟨⟨f.fr_meter * (f.earth.a' * X + f.x0), f.fr_meter * (f.earth.a' * Y + f.y0), f.vfr_meter * (c.z + f.z0), c.t⟩, j, ?_, ?_,
    fun ho => by rw [j1 ho, k0 ho], j2⟩
  · unfold Classic.forward Classic.new
    simp only [num_isNan, num_refuse_infinite, Bool.false_eq_true, or_self, if_false, hp, kf, num_mul, num_add, bind, Except.bind, pure, Except.pure]
  · unfold finish_angular z2_wrap_lat_out at hj
    unfold Classic.inverse Classic.new
    simp only [num_isNan, num_refuse_infinite, Bool.false_eq_true, or_self, if_false, num_mul, num_sub, num_add, cancel, ki, hz, hg, bind, Except.bind, pure,
      Except.pure, id_run, id_pure, Prod.mk.injEq] at hj ⊢
    by_cases ho : f.over = true
    · simp only [ho, not_true_eq_false, if_false] at hj ⊢
      injection hj with h1 _
      rw [h1]
    · have ho' : f.over = false := by simpa using ho
      simp only [ho', Bool.false_eq_true, not_false_eq_true, if_true] at hj ⊢
      injection hj with h1 _
      rw [h1]

/-- The exact transverse Mercator step (`+proj=utm`, `+proj=etmerc`), with or without `+over`, for every longitude it accepts within `0.09`
rad of its central meridian: back within `1e-13` rad and whole turns. -/
theorem z2_wrap_utm_step (f : Frame ℝ) (ha : f.earth.ra' * f.earth.a' = 1) (hn : |f.earth.n'| ≤ 1 / 500) (hk : f.k0 ≠ 0)
    (hu : f.fr_meter * f.to_meter = 1) (hv : f.vfr_meter * f.vto_meter = 1) (hr : f.prepare = .Run) (hg : f.geoc = false) (c : Coord ℝ)
    (lam : ℝ) (hp : prepare_forward f c.x c.y = .ok (lam, c.y)) (hy : |c.y| ≤ 3 / 2) (hl : |lam| ≤ 9 / 100) :
    ∃ q c', ∃ k : ℤ, (classic_tmerc f).forward c = .ok q ∧ (classic_tmerc f).inverse q = .ok c' ∧
      |c'.x - (c.x + 2 * π * k)| ≤ 1 / 10000000000000 ∧ |c'.y - c.y| ≤ 1 / 10000000000000 ∧ c'.z = c.z ∧ c'.t = c.t ∧
      (f.over = true ∨ |c.x| ≤ π - 1 / 100000000000 → k = 0) ∧ (f.over = false → |c'.x| < π + 1.0e-12) := by
  obtain ⟨X, Y, lam', phi', f1, f2, e1, e2⟩ := TmercOff.exact_round_trip f.earth 0.0 f.phi0 f.k0 0.0 0.0 hk hn lam c.y hl hy
  obtain ⟨K, hK⟩ : ∃ K, K = tmerc.Tmerc.from_radians f.earth 0.0 f.phi0 f.k0 0.0 0.0 := ⟨_, rfl⟩
  rw [← hK] at f1 f2
  have kf : K.toKernel.forward lam c.y = .ok (X, Y) := by
    show Except.mapError _ (tmerc.Tmerc.fwd_unit K lam c.y) = _
    rw [f1]; rfl
  have ki : K.toKernel.inverse X Y = .ok (lam', phi') := by
    show Except.mapError _ (tmerc.Tmerc.inv_unit K X Y) = _
    rw [f2]; rfl
  obtain ⟨q, j, a1, a2, a3, a4⟩ := z2_wrap_projection_near f K.toKernel (by rw [mul_comm]; exact ha) hu hv hr hg c lam X Y lam' phi' hp kf ki
  subst hK
  refine ⟨q, _, j, a1, a2, ?_, e2, rfl, rfl, ?_, a4⟩
  · simp only
    rw [show c.x + (lam' - lam) + 2 * π * j - (c.x + 2 * π * j) = lam' - lam by ring]
    exact e1
  · rintro (h | h)
    · exact a3 h
    · cases ho : f.over
      · refine z2_wrap_zero_turns 0 (c.x + (lam' - lam)) j ?_ (by simpa using a4 ho)
        rw [sub_zero]
        refine lt_of_le_of_lt (abs_add_le _ _) ?_
        norm_num at h e1 ⊢; linarith
      · exact a3 ho

/-- `unitconvert` from degrees to radians with any `+lon_wrap` of at most 392 degrees or none, then `utm`, with or without `+over`: the
pipeline answers, its inverse answers on that answer, and the point comes back within `1e-11` degree, its longitude a whole number of times
360 degrees away. That number is 0 for a longitude within `1e-9` degree of `(-180, 180)` without `+over`, and with it for a longitude in the
turn of the wrap. -/
theorem z2_wrap_deg_utm_pipeline (p : Pipeline ℝ) (hfp : p.forward_plan = plan p.steps false)
    (hip : p.inverse_plan = plan p.steps true) (hus : p.uses_stack = false)
    (u : UnitConvert ℝ) (hxy : u.xy_factor = π / 180) (hzf : u.z_factor = 1) (ti : u.t_in = none)
    (tu : u.t_out = none) (hright : u.right = .Radians) (hvf : u.vfr_meter = 1) (hz0 : u.z0 = 0)
    (hw : ∀ w, u.lon_wrap = some w → |w| ≤ 6.85)
    (hleft : u.left = .Degrees) (f : Frame ℝ) (ha : f.earth.ra' * f.earth.a' = 1) (hn : |f.earth.n'| ≤ 1 / 500)
    (hk : f.k0 ≠ 0) (hu : f.fr_meter * f.to_meter = 1) (hv : f.vfr_meter * f.vto_meter = 1) (hr : f.prepare = .Run)
    (hg : f.geoc = false) (n1 n2 : String)
    (hS : p.steps = #[⟨n1, false, false, false, u.toStep⟩, ⟨n2, false, false, false, classic_tmerc f⟩])
    (c : Coord ℝ) (hx : u.lon_wrap = none → |c.x| ≤ 572) (hy : |c.y| ≤ 85)
    (hl : f.over = false → |angle.adjlon (c.x * (π / 180) - f.from_greenwich - f.lam0)| ≤ 9 / 100)
    (hl' : f.over = true → |wrap_longitude u.lon_wrap (c.x * (π / 180)) - f.from_greenwich - f.lam0| ≤ 9 / 100) :
    ∃ e c', ∃ k : ℤ, p.forward c = .ok e ∧ p.inverse e = .ok c' ∧
      |c'.x - (c.x + 360 * k)| ≤ 1 / 100000000000 ∧ |c'.y - c.y| ≤ 1 / 100000000000 ∧ c'.z = c.z ∧ c'.t = c.t ∧
      (f.over = false → |c.x| ≤ 180 - 1 / 1000000000 → k = 0) ∧
      (f.over = true → (∀ w, u.lon_wrap = some w → |c.x * (π / 180) - w| < π) → k = 0) := by
  have hpi := pi_gt_d4
  have hpi' := pi_lt_d4
  have faith : ∀ s ∈ p.steps, Faithful s.inner := by
    intro s hs
    rw [hS] at hs
    simp at hs
    rcases hs with rfl | rfl
    · exact UnitConvert.affine_faithful u
    · intro inv a h
      exact absurd (show (none : Option (Affine ℝ)) = some a from h) (by simp)
  have hrad : (Horizontal.Degrees : Horizontal) ≠ .Radians := by decide
  obtain ⟨X, hX⟩ : ∃ X, X = wrap_longitude u.lon_wrap (c.x * (π / 180)) := ⟨_, rfl⟩
  have uf : u.forward c = .ok ⟨X, c.y * (π / 180), c.z, c.t⟩ := by
    unfold UnitConvert.forward UnitConvert.convert convert_time
    simp only [num_isFinite, bind, Except.bind, not_true_eq_false, if_false, ti, tu, num_mul, num_add, id_run, id_pure, pure, Except.pure, hright, if_true, hxy, hzf, hvf, hz0,
      mul_one, one_mul, add_zero, hX]
  have ub (q : Coord ℝ) : u.inverse q = .ok ⟨q.x * (1 / (π / 180)), q.y * (1 / (π / 180)), q.z, q.t⟩ := by
    unfold UnitConvert.inverse UnitConvert.convert convert_time_inverse convert_time
    simp only [num_isFinite, bind, Except.bind, not_true_eq_false, if_false, ti, tu, hleft, hrad, num_mul, num_div, num_ofScientific, id_run, id_pure, pure, Except.pure, if_false,
      hxy, hzf]
    norm_num
  have d : ∀ x b : ℝ, |x| ≤ b → |x * (π / 180)| ≤ b * (π / 180) := by
    intro x b h
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < π / 180)]
    exact mul_le_mul_of_nonneg_right h (by positivity)
  have ten : |X| ≤ 10 := by
    rw [hX]
    cases ho : u.lon_wrap with
    | none =>
      have := d _ _ (hx ho)
      have e : wrap_longitude none (c.x * (π / 180)) = c.x * (π / 180) := by simp [wrap_longitude]
      rw [e]; linarith
    | some w =>
      have s := (wrap_longitude_spec w (c.x * (π / 180))).2
      have t := abs_add_le (wrap_longitude (some w) (c.x * (π / 180)) - w) w
      rw [sub_add_cancel] at t
      have hw' := hw w ho
      norm_num at hw' s t ⊢; linarith
  have by' : |c.y * (π / 180)| ≤ 3 / 2 := (d _ _ hy).trans (by linarith)
  obtain ⟨m, hm, m0⟩ := z2_wrap_moves u.lon_wrap (c.x * (π / 180))
  rw [← hX] at hm
  have yy : |c.y * (π / 180)| ≤ π / 2 := by linarith
  obtain ⟨lam, hp⟩ : ∃ lam, prepare_forward f X (c.y * (π / 180)) = .ok (lam, c.y * (π / 180)) := by
    have ten' : ¬ (10.0 : ℝ) < |X| := by norm_num; exact ten
    unfold prepare_forward
    simp only [latitude_gate_ok _ yy, num_isFinite, not_true, or_self, if_false, hr, reduceCtorEq, num_abs, num_gt, num_pi, num_sub,
      num_ofScientific, ten', hg, Bool.false_eq_true, bind, Except.bind, pure, Except.pure]
    by_cases a : π < |X| <;> by_cases ho : f.over = true <;>
      simp only [a, ho, if_true, if_false, not_true_eq_false, not_false_eq_true] <;> exact ⟨_, rfl⟩
  have near : |lam| ≤ 9 / 100 := by
    obtain ⟨-, ⟨k, hk', k0⟩, r, -⟩ := z2_wrap_enter f _ _ lam _ hr hp
    cases ho : f.over
    · obtain ⟨j, hj⟩ := angle.adjlon_congr (c.x * (π / 180) - f.from_greenwich - f.lam0)
      have h := hl ho
      obtain ⟨a, ea⟩ : ∃ a, a = angle.adjlon (c.x * (π / 180) - f.from_greenwich - f.lam0) := ⟨_, rfl⟩
      rw [← ea] at hj h
      have e : lam = a + 2 * π * ((j + m + k : ℤ) : ℝ) := by rw [hk', hm, hj]; push_cast; ring
      have z := z2_wrap_zero_turns 0 a (j + m + k) (by rw [sub_zero]; norm_num at h ⊢; linarith) (by rw [← e, sub_zero]; exact r ho)
      rw [e, z]; simpa using h
    · have h := hl' ho
      rw [← hX] at h
      rw [hk', k0 ho]; simpa using h
  obtain ⟨e, g, k, t1, t2, b1, b2, b3, b4, k0, gx⟩ := z2_wrap_utm_step f ha hn hk hu hv hr hg ⟨X, c.y * (π / 180), c.z, c.t⟩ lam hp by' near
  simp only at b1 b2 b3 b4 k0
  have okb {β γ : Type} (a : β) (k : β → Except TransformError γ) : ((Except.ok a : Except TransformError β) >>= k) = k a := rfl
  have o0 : (ordered p.steps false).toList = p.steps.toList := by rw [hS]; simp [ordered]
  have o1 : (ordered p.steps true).toList = p.steps.toList.reverse := by rw [hS]; simp [ordered]
  have fw : p.forward c = .ok e := by
    have : p.forward c = run p.forward_plan c := by
      unfold Pipeline.forward
      simp only [hus, Bool.false_eq_true, not_false_eq_true, if_true]
    rw [this, hfp, plan_correct p.steps false faith, o0, hS]
    have s1 : u.toStep.forward c = .ok ⟨X, c.y * (π / 180), c.z, c.t⟩ := uf
    simp [stepPoint, List.foldlM_cons, s1, okb, t1]
  have bw : p.inverse e = .ok ⟨g.x * (1 / (π / 180)), g.y * (1 / (π / 180)), g.z, g.t⟩ := by
    have : p.inverse e = run p.inverse_plan e := by
      unfold Pipeline.inverse
      simp only [hus, Bool.false_eq_true, not_false_eq_true, if_true]
    rw [this, hip, plan_correct p.steps true faith, o1, hS]
    have s1 : u.toStep.inverse g = .ok ⟨g.x * (1 / (π / 180)), g.y * (1 / (π / 180)), g.z, g.t⟩ := ub g
    simp [stepPoint, List.foldlM_cons, t2, okb, s1]
  have back : ∀ a b : ℝ, |a - b * (π / 180)| ≤ 1 / 10000000000000 → |a * (1 / (π / 180)) - b| ≤ 1 / 100000000000 := by
    intro a b h
    have eq : a * (1 / (π / 180)) - b = (a - b * (π / 180)) * (180 / π) := by field_simp
    have k : |180 / π| ≤ 100 := by
      rw [abs_of_pos (by positivity), div_le_iff₀ pi_pos]; linarith
    rw [eq, abs_mul]
    exact (mul_le_mul h k (abs_nonneg _) (by norm_num)).trans (by norm_num)
  have lon : |g.x * (1 / (π / 180)) - (c.x + 360 * ((m + k : ℤ) : ℝ))| ≤ 1 / 100000000000 := by
    apply back
    convert b1 using 2
    rw [hm]; push_cast; ring
  refine ⟨e, _, m + k, fw, bw, lon, back _ _ b2, b3, b4, fun ho h => ?_, fun ho h => ?_⟩
  · have gx := gx ho
    have rad := d _ _ h
    refine z2_wrap_zero_turns 0 (c.x * (π / 180) + (g.x - (X + 2 * π * k))) (m + k) ?_ ?_
    · rw [sub_zero]
      refine lt_of_le_of_lt (abs_add_le _ _) ?_
      norm_num at b1 rad ⊢
      linarith
    · rw [sub_zero]
      convert gx using 2
      rw [hm]; push_cast; ring
  · rw [m0 h, k0 (Or.inl ho)]; rfl

end ProjModel
