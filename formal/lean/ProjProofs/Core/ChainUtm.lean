import ProjProofs.Core.Infinite
import ProjProofs.LemmasB
import ProjProofs.Core.Frame
import ProjProofs.Core.Plan
import ProjProofs.Projections.Conversions
import ProjProofs.Projections.TmercOffRound
import ProjModel.Gen.engine.s02
import ProjModel.Gen.engine.s03

/-! # The `utm`/`etmerc` step, alone and behind `unitconvert` from degrees: forward then inverse, with its bound -/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace ProjModel.ChainJ6

open ProjModel.Gen ProjModel.Gen.engine ProjModel.Gen.engine.plan ProjModel.Gen.projections.conversions LotC

private theorem ok_bind {β γ : Type} (a : β) (k : β → Except TransformError γ) :
    ((Except.ok a : Except TransformError β) >>= k) = k a := rfl

/-- The exact transverse Mercator step (what `+proj=utm` and `+proj=etmerc` build) behind its frame: within `0.09`
rad of the central meridian and `1.5` rad of latitude, forward and inverse answer, longitude and latitude come back
to `1e-13` rad, height and time exactly. -/
theorem classic_tmerc_step_round_trip (f : Frame ℝ) (ha : f.earth.ra' * f.earth.a' = 1) (hn : |f.earth.n'| ≤ 1 / 500)
    (hk : f.k0 ≠ 0) (hu : f.fr_meter * f.to_meter = 1) (hv : f.vfr_meter * f.vto_meter = 1) (hr : f.prepare = .Run)
    (hg : f.geoc = false) (ho : f.over = false) (c : Coord ℝ) (hx : |c.x| ≤ Real.pi - 1 / 100000000000)
    (hy : |c.y| ≤ 3 / 2) (hl : |angle.adjlon (c.x - f.from_greenwich - f.lam0)| ≤ 9 / 100) :
    ∃ d c', (classic_tmerc f).forward c = .ok d ∧ (classic_tmerc f).inverse d = .ok c' ∧
      |c'.x - c.x| ≤ 1 / 10000000000000 ∧ |c'.y - c.y| ≤ 1 / 10000000000000 ∧ c'.z = c.z ∧ c'.t = c.t := by
  have hpi := Real.pi_gt_d4
  obtain ⟨lam, hlam⟩ : ∃ l, l = angle.adjlon (c.x - f.from_greenwich - f.lam0) := ⟨_, rfl⟩
  rw [← hlam] at hl
  obtain ⟨X, Y, lam', phi', f1, f2, e1, e2⟩ :=
    TmercOff.exact_round_trip f.earth 0.0 f.phi0 f.k0 0.0 0.0 hk hn lam c.y hl hy
  obtain ⟨K, hK⟩ : ∃ K, K = tmerc.Tmerc.from_radians f.earth 0.0 f.phi0 f.k0 0.0 0.0 := ⟨_, rfl⟩
  rw [← hK] at f1 f2
  have hx' : |c.x| ≤ Real.pi := by linarith
  have hy' : |c.y| ≤ Real.pi / 2 := hy.trans (by linarith)
  have hp : prepare_forward f c.x c.y = .ok (lam, c.y) := by
    rw [prepare_forward_ok f c.x c.y hr hg hx' hy', ho, hlam]
    rfl
  have kf : K.toKernel.forward lam c.y = .ok (X, Y) := by
    show Except.mapError _ (tmerc.Tmerc.fwd_unit K lam c.y) = _
    rw [f1]; rfl
  have ki : K.toKernel.inverse X Y = .ok (lam', phi') := by
    show Except.mapError _ (tmerc.Tmerc.inv_unit K X Y) = _
    rw [f2]; rfl
  obtain ⟨d, hd⟩ : ∃ d : Coord ℝ, d = ⟨f.fr_meter * (f.earth.a' * X + f.x0), f.fr_meter * (f.earth.a' * Y + f.y0),
    f.vfr_meter * (c.z + f.z0), c.t⟩ := ⟨_, rfl⟩
  have fw : (Classic.new f K.toKernel).forward c = .ok d := by
    unfold Classic.forward Classic.new
    simp only [num_isNan, num_refuse_infinite_then, Bool.false_eq_true, or_self, ite_false, hp, ok_bind, kf]
    rw [hd]; rfl
  obtain ⟨c', hc⟩ : ∃ c' : Coord ℝ, c' = ⟨angle.adjlon (lam' + f.from_greenwich + f.lam0), phi', c.z, c.t⟩ := ⟨_, rfl⟩
  have bw : (Classic.new f K.toKernel).inverse d = .ok c' := by
    have hu' : f.to_meter * f.fr_meter = 1 := by rw [mul_comm]; exact hu
    have hv' : f.vto_meter * f.vfr_meter = 1 := by rw [mul_comm]; exact hv
    have cancel : ∀ v off : ℝ, (f.to_meter * (f.fr_meter * (f.earth.a' * v + off)) - off) * f.earth.ra' = v := by
      intro v off
      rw [← mul_assoc, hu', one_mul, add_sub_cancel_right, mul_comm, ← mul_assoc, ha, one_mul]
    have hz : f.vto_meter * (f.vfr_meter * (c.z + f.z0)) - f.z0 = c.z := by
      rw [← mul_assoc, hv', one_mul, add_sub_cancel_right]
    rw [hd, hc]
    unfold Classic.inverse Classic.new
    simp only [num_isNan, num_refuse_infinite_then, Bool.false_eq_true, or_self, ite_false, num_mul, num_sub, cancel, ki, ok_bind, hg, ho, hz,
      num_add, not_false_eq_true, ite_true]
    rfl
  have es : lam' + f.from_greenwich + f.lam0 =
      lam + f.from_greenwich + f.lam0 + (lam' - lam) := by ring
  obtain ⟨k, hk'⟩ := angle.adjlon_congr (c.x - f.from_greenwich - f.lam0)
  have eq : lam + f.from_greenwich + f.lam0 = c.x - 2 * Real.pi * k := by rw [hlam, hk']; ring
  have lon : |angle.adjlon (lam' + f.from_greenwich + f.lam0) - c.x| ≤ 1 / 10000000000000 := by
    have small : |c.x + (lam' - lam)| < Real.pi - 1.0e-12 := by
      refine lt_of_le_of_lt (abs_add_le _ _) ?_
      norm_num; linarith
    have e : lam' + f.from_greenwich + f.lam0 = c.x + (lam' - lam) + 2 * Real.pi * ((-k : ℤ) : ℝ) := by
      rw [es, eq]; push_cast; ring
    rw [e, angle.adjlon_add_turns _ _ small, add_sub_cancel_left]
    exact e1
  subst hK
  refine ⟨d, c', fw, bw, ?_, ?_, ?_, ?_⟩
  · rw [hc]; exact lon
  · rw [hc]; exact e2
  · rw [hc]
  · rw [hc]

/-- `unitconvert` from degrees to radians, then `utm`: the pipeline answers, its inverse answers on that answer, and
longitude and latitude come back to `1e-11` degree, height and time exactly. -/
theorem deg_utm_pipeline_round_trip (p : Pipeline ℝ) (hfp : p.forward_plan = plan p.steps false)
    (hip : p.inverse_plan = plan p.steps true) (hus : p.uses_stack = false)
    (u : UnitConvert ℝ) (hxy : u.xy_factor = Real.pi / 180) (hzf : u.z_factor = 1) (ti : u.t_in = none)
    (tu : u.t_out = none) (hright : u.right = .Radians) (hvf : u.vfr_meter = 1) (hz0 : u.z0 = 0)
    (hlw : u.lon_wrap = none)
    (hleft : u.left = .Degrees) (f : Frame ℝ) (ha : f.earth.ra' * f.earth.a' = 1) (hn : |f.earth.n'| ≤ 1 / 500)
    (hk : f.k0 ≠ 0) (hu : f.fr_meter * f.to_meter = 1) (hv : f.vfr_meter * f.vto_meter = 1) (hr : f.prepare = .Run)
    (hg : f.geoc = false) (ho : f.over = false) (n1 n2 : String)
    (hS : p.steps = #[⟨n1, false, false, false, u.toStep⟩, ⟨n2, false, false, false, classic_tmerc f⟩])
    (c : Coord ℝ) (hx : |c.x| ≤ 179) (hy : |c.y| ≤ 85)
    (hl : |angle.adjlon (c.x * (Real.pi / 180) - f.from_greenwich - f.lam0)| ≤ 9 / 100) :
    ∃ e c', p.forward c = .ok e ∧ p.inverse e = .ok c' ∧
      |c'.x - c.x| ≤ 1 / 100000000000 ∧ |c'.y - c.y| ≤ 1 / 100000000000 ∧ c'.z = c.z ∧ c'.t = c.t := by
  have hpi := Real.pi_gt_d4
  have hpi' := Real.pi_lt_d4
  have faith : ∀ s ∈ p.steps, Faithful s.inner := by
    intro s hs
    rw [hS] at hs
    simp at hs
    rcases hs with rfl | rfl
    · exact UnitConvert.affine_faithful u
    · intro inv a h
      exact absurd (show (none : Option (Affine ℝ)) = some a from h) (by simp)
  have hrad : (Horizontal.Degrees : Horizontal) ≠ .Radians := by decide
  have uf : u.forward c = .ok ⟨c.x * (Real.pi / 180), c.y * (Real.pi / 180), c.z, c.t⟩ := by
    unfold UnitConvert.forward UnitConvert.convert convert_time
    simp only [num_isFinite, bind, Except.bind, not_true_eq_false, if_false, ti, tu, num_mul, num_add, id_run, id_pure, pure, Except.pure, hright, if_true, hxy, hzf, hvf, hz0,
      mul_one, one_mul, add_zero, hlw, wrap_longitude]
  have ub (q : Coord ℝ) : u.inverse q = .ok ⟨q.x * (1 / (Real.pi / 180)), q.y * (1 / (Real.pi / 180)), q.z, q.t⟩ := by
    unfold UnitConvert.inverse UnitConvert.convert convert_time_inverse convert_time
    simp only [num_isFinite, bind, Except.bind, not_true_eq_false, if_false, ti, tu, hleft, hrad, num_mul, num_div, num_ofScientific, id_run, id_pure, pure, Except.pure, if_false,
      hxy, hzf]
    norm_num
  have d : ∀ x b : ℝ, |x| ≤ b → |x * (Real.pi / 180)| ≤ b * (Real.pi / 180) := by
    intro x b h
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < Real.pi / 180)]
    exact mul_le_mul_of_nonneg_right h (by positivity)
  have bx : |c.x * (Real.pi / 180)| ≤ Real.pi - 1 / 100000000000 := by
    refine (d _ _ hx).trans ?_
    linarith
  have by' : |c.y * (Real.pi / 180)| ≤ 3 / 2 := (d _ _ hy).trans (by linarith)
  obtain ⟨e, g, t1, t2, b1, b2, b3, b4⟩ := classic_tmerc_step_round_trip f ha hn hk hu hv hr hg ho
    ⟨c.x * (Real.pi / 180), c.y * (Real.pi / 180), c.z, c.t⟩ bx by' hl
  simp only at b1 b2 b3 b4
  have o0 : (ordered p.steps false).toList = p.steps.toList := by rw [hS]; simp [ordered]
  have o1 : (ordered p.steps true).toList = p.steps.toList.reverse := by rw [hS]; simp [ordered]
  have fw : p.forward c = .ok e := by
    have : p.forward c = run p.forward_plan c := by
      unfold Pipeline.forward
      simp only [hus, Bool.false_eq_true, not_false_eq_true, if_true]
    rw [this, hfp, plan_correct p.steps false faith, o0, hS]
    have s1 : u.toStep.forward c = .ok ⟨c.x * (Real.pi / 180), c.y * (Real.pi / 180), c.z, c.t⟩ := uf
    simp [stepPoint, List.foldlM_cons, s1, ok_bind, t1]
  have bw : p.inverse e = .ok ⟨g.x * (1 / (Real.pi / 180)), g.y * (1 / (Real.pi / 180)), g.z, g.t⟩ := by
    have : p.inverse e = run p.inverse_plan e := by
      unfold Pipeline.inverse
      simp only [hus, Bool.false_eq_true, not_false_eq_true, if_true]
    rw [this, hip, plan_correct p.steps true faith, o1, hS]
    have s1 : u.toStep.inverse g = .ok ⟨g.x * (1 / (Real.pi / 180)), g.y * (1 / (Real.pi / 180)), g.z, g.t⟩ := ub g
    simp [stepPoint, List.foldlM_cons, t2, ok_bind, s1]
  have back : ∀ a b : ℝ, |a - b * (Real.pi / 180)| ≤ 1 / 10000000000000 →
      |a * (1 / (Real.pi / 180)) - b| ≤ 1 / 100000000000 := by
    intro a b h
    have eq : a * (1 / (Real.pi / 180)) - b = (a - b * (Real.pi / 180)) * (180 / Real.pi) := by
      field_simp
    have k : |180 / Real.pi| ≤ 100 := by
      rw [abs_of_pos (by positivity), div_le_iff₀ Real.pi_pos]; linarith
    rw [eq, abs_mul]
    exact (mul_le_mul h k (abs_nonneg _) (by norm_num)).trans (by norm_num)
  exact ⟨e, _, fw, bw, back _ _ b1, back _ _ b2, b3, b4⟩

end ProjModel.ChainJ6
