import ProjProofs.Core.Infinite
import ProjProofs.Core.Plan
import ProjProofs.Projections.Conversions
import ProjModel.Gen.engine.s02
import ProjModel.Gen.engine.s03
import ProjProofs.Core.Z1Wrap

/-! # `+lon_wrap` in front of a projection changes nothing

A step that takes longitudes accepts any that `+lon_wrap` can write up to 10 rad, and reduces it to the turn of its central meridian. -/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false

namespace ProjModel

open LotC Real Gen Gen.engine Gen.engine.plan Gen.projections.conversions

/-- The way into a frame without `+over`: a longitude and the same one whole turns away give the same point, away from the meridian
opposite to the central one. -/
theorem z1_prepare_turns (f : Frame ℝ) (x y : ℝ) (k : ℤ) (hr : f.prepare = .Run) (ho : f.over = false) (h1 : |x| ≤ 10)
    (h2 : |x + 2 * π * k| ≤ 10) (h : |angle.adjlon (x - f.from_greenwich - f.lam0)| < π - 1.0e-12) :
    prepare_forward f (x + 2 * π * k) y = prepare_forward f x y := by
  obtain ⟨j, hj⟩ := angle.adjlon_congr (x - f.from_greenwich - f.lam0)
  obtain ⟨r, e⟩ : ∃ r, r = angle.adjlon (x - f.from_greenwich - f.lam0) := ⟨_, rfl⟩
  rw [← e] at h hj
  have same : ∀ m : ℤ, angle.adjlon (x + 2 * π * m - f.from_greenwich - f.lam0) = r := by
    intro m
    rw [show x + 2 * π * m - f.from_greenwich - f.lam0 = r + 2 * π * ((j + m : ℤ) : ℝ) by push_cast; linarith, angle.adjlon_add_turns r _ h]
  have one : ∀ (m : ℤ) (z : ℝ), z = x + 2 * π * m → |z| ≤ 10 → prepare_forward f z y = (do
      let t ← latitude_gate y
      pure (r, if f.geoc = true then geocentric_to_geographic t f.factor_one_es else t)) := by
    intro m z hz hb
    have two : angle.adjlon (angle.adjlon z - f.from_greenwich - f.lam0) = r := by
      obtain ⟨i, hi⟩ := angle.adjlon_congr z
      rw [hi, hz, show x + 2 * π * m - 2 * π * i = x + 2 * π * ((m - i : ℤ) : ℝ) by push_cast; ring, same]
    have near : angle.adjlon (z - f.from_greenwich - f.lam0) = r := by rw [hz]; exact same m
    have ten : ¬ (10.0 : ℝ) < |z| := by norm_num; exact hb
    unfold prepare_forward
    simp only [num_isFinite, not_true, or_self, if_false, hr, reduceCtorEq, num_abs, num_gt, num_pi, num_sub, num_ofScientific, ten, ho,
      Bool.false_eq_true, not_false_eq_true, if_true]
    cases latitude_gate y with
    | error e => rfl
    | ok t =>
      simp only [bind, Except.bind, pure, Except.pure]
      by_cases p : π < |z| <;> by_cases g : f.geoc = true <;> simp only [p, g, if_true, if_false, two, near, Bool.false_eq_true]
  rw [one k _ rfl h2, one 0 x (by simp) h1]

/-- Hence any projection gives the same point for them. -/
theorem z1_classic_turns (f : Frame ℝ) (K : Kernel ℝ) (c : Coord ℝ) (k : ℤ) (hr : f.prepare = .Run) (ho : f.over = false) (h1 : |c.x| ≤ 10)
    (h2 : |c.x + 2 * π * k| ≤ 10) (h : |angle.adjlon (c.x - f.from_greenwich - f.lam0)| < π - 1.0e-12) :
    (Classic.new f K).forward { c with x := c.x + 2 * π * k } = (Classic.new f K).forward c := by
  unfold Classic.forward Classic.new
  simp only [num_isNan, num_refuse_infinite_then, z1_prepare_turns f c.x c.y k hr ho h1 h2 h]

/-- And so does the conversion to geocentric coordinates. -/
theorem z1_cart_turns (s : CartStep ℝ) (c : Coord ℝ) (k : ℤ) (hr : s.frame.prepare = .Run) (ho : s.frame.over = false) (h1 : |c.x| ≤ 10)
    (h2 : |c.x + 2 * π * k| ≤ 10) (h : |angle.adjlon (c.x - s.frame.from_greenwich - s.frame.lam0)| < π - 1.0e-12) :
    s.forward { c with x := c.x + 2 * π * k } = s.forward c := by
  unfold CartStep.forward
  simp only [z1_prepare_turns s.frame c.x c.y k hr ho h1 h2 h]

/-- `unitconvert` to radians with `+lon_wrap`, then a projection: the pipeline gives what it gives without the wrap, for a wrap that keeps
its turn within 10 rad (6.85 rad is 392 degrees). -/
theorem z1_wrap_then_projection (p q : Pipeline ℝ) (hp : p.forward_plan = plan p.steps false) (hq : q.forward_plan = plan q.steps false)
    (up : p.uses_stack = false) (uq : q.uses_stack = false) (u : UnitConvert ℝ) (w : ℝ) (hw : |w| ≤ 6.85) (hright : u.right = .Radians)
    (f : Frame ℝ) (K : Kernel ℝ) (hr : f.prepare = .Run) (ho : f.over = false) (n1 n2 : String)
    (hP : p.steps = #[⟨n1, false, false, false, { u with lon_wrap := some w }.toStep⟩, ⟨n2, false, false, false, (Classic.new f K).toStep⟩])
    (hQ : q.steps = #[⟨n1, false, false, false, { u with lon_wrap := none }.toStep⟩, ⟨n2, false, false, false, (Classic.new f K).toStep⟩])
    (c : Coord ℝ) (hx : |c.x * u.xy_factor| ≤ 10)
    (h : |angle.adjlon (c.x * u.xy_factor - f.from_greenwich - f.lam0)| < π - 1.0e-12) : p.forward c = q.forward c := by
  have faith : ∀ v : UnitConvert ℝ, ∀ s ∈ (#[⟨n1, false, false, false, v.toStep⟩, ⟨n2, false, false, false, (Classic.new f K).toStep⟩] : Array (PipeStep ℝ)),
      Faithful s.inner := by
    intro v s hs
    simp at hs
    rcases hs with rfl | rfl
    · exact UnitConvert.affine_faithful v
    · intro inv a h
      exact absurd (show (none : Option (Affine ℝ)) = some a from h) (by simp)
  have fp : p.forward c = run p.forward_plan c := by
    unfold Pipeline.forward
    simp only [up, Bool.false_eq_true, not_false_eq_true, if_true]
  have fq : q.forward c = run q.forward_plan c := by
    unfold Pipeline.forward
    simp only [uq, Bool.false_eq_true, not_false_eq_true, if_true]
  have op : ∀ v : UnitConvert ℝ, (ordered (#[⟨n1, false, false, false, v.toStep⟩, ⟨n2, false, false, false, (Classic.new f K).toStep⟩] : Array (PipeStep ℝ))
      false).toList = [⟨n1, false, false, false, v.toStep⟩, ⟨n2, false, false, false, (Classic.new f K).toStep⟩] := by
    intro v; simp [ordered]
  rw [fp, fq, hp, hq, plan_correct p.steps false (by rw [hP]; exact faith _), plan_correct q.steps false (by rw [hQ]; exact faith _), hP, hQ, op, op]
  cases time : convert_time c.t u.t_in u.t_out with
  | error e =>
    have no : ∀ o : Option ℝ, { u with lon_wrap := o }.toStep.forward c = .error e := by
      intro o
      show UnitConvert.forward _ c = _
      unfold UnitConvert.forward UnitConvert.convert
      simp only [time, bind, Except.bind]
    simp only [stepPoint, List.foldlM_cons, no, bind, Except.bind, ne_eq, not_true_eq_false, if_false]
  | ok d =>
  obtain ⟨a, b, e1⟩ : ∃ a b, ∀ o : Option ℝ, { u with lon_wrap := o }.toStep.forward c = .ok ⟨wrap_longitude o (c.x * u.xy_factor), a, b, d⟩ := by
    refine ⟨c.y * u.xy_factor, u.vfr_meter * (c.z * u.z_factor + u.z0), fun o => ?_⟩
    show UnitConvert.forward _ c = _
    unfold UnitConvert.forward UnitConvert.convert
    simp only [time, bind, Except.bind, num_mul, num_add, id_run, id_pure, pure, Except.pure, hright, if_true]
  have wrapped : |wrap_longitude (some w) (c.x * u.xy_factor)| ≤ 10 := by
    have s := (wrap_longitude_spec w (c.x * u.xy_factor)).2
    have t := abs_add_le (wrap_longitude (some w) (c.x * u.xy_factor) - w) w
    rw [sub_add_cancel] at t
    have g := pi_lt_d4
    norm_num at hw s t g ⊢; linarith
  obtain ⟨k, hk⟩ := z1_wrap_turns (some w) (c.x * u.xy_factor)
  have same := z1_classic_turns f K ⟨c.x * u.xy_factor, a, b, d⟩ k hr ho hx (by simpa only [← hk] using wrapped) h
  have s1 := e1 (some w)
  have s2 := e1 none
  rw [hk] at s1
  simp only [wrap_longitude] at s2
  simp only [stepPoint, List.foldlM_cons, List.foldlM_nil, s1, s2, bind, Except.bind, Bool.false_eq_true, if_false, bne_self_eq_false]
  exact congrArg (fun r => Except.bind r pure) same

end ProjModel
