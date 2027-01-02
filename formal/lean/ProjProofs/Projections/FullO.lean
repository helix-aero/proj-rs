import ProjProofs.Core.Infinite
import ProjProofs.Core.EngineFrame
import ProjProofs.Core.Frame
import ProjProofs.Core.RoundTripBounds
import ProjProofs.Projections.Laea
import ProjProofs.Projections.EllALaea
import ProjProofs.Projections.EllALaeaP
import ProjModel.Gen.engine.s01
import ProjModel.Gen.engine.s03

/-! # Final round trip of the oblique ellipsoidal `laea` (EPSG 3035 and alike) -/

set_option linter.all false
set_option linter.deprecated false

namespace ProjModel.Gen.projections.laea

open Real LemmasB

/-- `+proj=laea` on an ellipsoid with the origin away from the equator and the poles: the constants of the kernel built.
`β₁` is the authalic latitude of the origin, as the program computes it. -/
theorem build_oblique (params : Gen.engine.Params) (frame : Gen.engine.Frame ℝ) (hes : frame.earth.es ≠ 0)
    (hee : frame.earth.es = frame.earth.e * frame.earth.e) (e0 : 0 ≤ frame.earth.e) (e1 : frame.earth.e < 1)
    (hp : 1e-10 ≤ |frame.phi0|) (hp' : |frame.phi0| < π / 2 - 1e-10) (β₁ : ℝ)
    (hβ₁ : β₁ = Gen.projmath.authalic_forward frame.phi0 (sin frame.phi0) frame.earth.n' frame.earth.e
      (1 - frame.earth.es) (Gen.projmath.authalic_q 1 frame.earth.e (1 - frame.earth.es)))
    (hb1 : |β₁| < π / 2) :
    ∃ o : Laea ℝ, (build "laea" params frame =
          .ok (some (Gen.engine.classic_step frame (Laea.toKernel o))) ∨
        build "laea" params frame = .ok (some (Gen.engine.classic_step_batch frame (Laea.toKernel o) default))) ∧
      o.mode = .Oblique ∧ o.BuiltEllipsoid β₁ ∧ o.n = frame.earth.n' := by
  have hq := authalic_q_one_pos e0 e1
  rw [← hee] at hq
  have hr : 0 < √(1 / 2 * Gen.projmath.authalic_q 1 frame.earth.e (1 - frame.earth.es)) :=
    sqrt_pos.mpr (by linarith)
  have hlt : |frame.phi0| < π / 2 := by have : (0 : ℝ) < 1e-10 := by norm_num
                                        linarith
  have hz : ¬ |(|frame.phi0| - π / 2)| < 1e-10 := by
    rw [abs_sub_comm, abs_of_pos (by linarith)]; linarith
  have hz' : ¬ |frame.phi0| < 1e-10 := not_lt.mpr hp
  have hc : 0 < cos frame.phi0 := cos_pos' hlt
  have hcb : 0 < cos β₁ := cos_pos' hb1
  have hw : 0 < 1 - frame.earth.es * sin frame.phi0 * sin frame.phi0 := by
    have s1 := sin_sq_le_one frame.phi0
    have h1 : frame.earth.es < 1 := by rw [hee]; nlinarith
    have h0 : 0 ≤ frame.earth.es := by rw [hee]; positivity
    nlinarith [sq_nonneg (sin frame.phi0)]
  have hdd : 0 < cos frame.phi0 / (√(1 - frame.earth.es * sin frame.phi0 * sin frame.phi0) *
      √(1 / 2 * Gen.projmath.authalic_q 1 frame.earth.e (1 - frame.earth.es)) * cos β₁) :=
    div_pos hc (mul_pos (mul_pos (sqrt_pos.mpr hw) hr) hcb)
  unfold build
  simp only [ne_eq, not_true_eq_false, ite_false, pure_bind, Gen.ellipsoid.Ellipsoid.es',
    Gen.ellipsoid.Ellipsoid.e', Gen.ellipsoid.Ellipsoid.one_es]
  num_goal
  simp only [fracPi2_real, EPS10, show (1.0e-10 : ℝ) = 1e-10 by norm_num, hz, hz',
    show (0.0 : ℝ) = 0 by norm_num, show (1.0 : ℝ) = 1 by norm_num,
    show (0.5 : ℝ) = 1 / 2 by norm_num, hes, not_false_eq_true, decide_true, ite_true, ite_false, ← hβ₁]
  split
  · refine ⟨_, Or.inr rfl, rfl, ⟨rfl, hq, fun _ => ⟨hb1, rfl, rfl, hdd, hr, rfl, rfl⟩,
      fun h => Mode.noConfusion h⟩, rfl⟩
  · refine ⟨_, Or.inl rfl, rfl, ⟨rfl, hq, fun _ => ⟨hb1, rfl, rfl, hdd, hr, rfl, rfl⟩,
      fun h => Mode.noConfusion h⟩, rfl⟩

end ProjModel.Gen.projections.laea

namespace ProjModel.Gen.projections.FullO

open Real LemmasB LotC

/-- The longitude a kernel receives: from the prime and central meridians, wrapped unless `+over`. -/
noncomputable def lamOf (f : Gen.engine.Frame ℝ) (lon : ℝ) : ℝ :=
  if f.over then lon - f.from_greenwich - f.lam0 else Gen.angle.adjlon (lon - f.from_greenwich - f.lam0)

/-- The whole classic step around any kernel, in a frame with consistent units and no `+geoc`: if the kernel inverse
answers `(lam, phi')` at the point the forward produced, the step inverse answers the input with latitude `phi'`. -/
private theorem classic_frame (f : Gen.engine.Frame ℝ) (ha : f.earth.a * f.earth.ra = 1)
    (hu : f.fr_meter * f.to_meter = 1) (hv : f.vfr_meter * f.vto_meter = 1) (hr : f.prepare = .Run) (hg : f.geoc = false) (K : Gen.engine.Kernel ℝ)
    (c d : Gen.engine.Coord ℝ) (phi' : ℝ) (hx : |c.x| < π - 1.0e-12) (hy : |c.y| ≤ π / 2)
    (ok : (Gen.engine.classic_step f K).forward c = .ok d)
    (hk : ∀ x y, K.forward (lamOf f c.x) c.y = .ok (x, y) → x = (f.to_meter * d.x - f.x0) * f.earth.ra →
      y = (f.to_meter * d.y - f.y0) * f.earth.ra → K.inverse x y = .ok (lamOf f c.x, phi')) :
    (Gen.engine.classic_step f K).inverse d = .ok { c with y := phi' } := by
  have hu' : f.to_meter * f.fr_meter = 1 := by rw [mul_comm]; exact hu
  have hv' : f.vto_meter * f.vfr_meter = 1 := by rw [mul_comm]; exact hv
  have hx' : |c.x| < π := by norm_num at hx; linarith
  have hp : Gen.engine.prepare_forward f c.x c.y = .ok (lamOf f c.x, c.y) :=
    Gen.engine.prepare_forward_ok f c.x c.y hr hg hx'.le hy
  have back := Gen.engine.finish_prepare f c.x c.y _ _ hr hg hx hy hp
  have e : Gen.engine.finish_angular f (lamOf f c.x) c.y =
      (if f.over = true then lamOf f c.x + f.from_greenwich + f.lam0
        else Gen.angle.adjlon (lamOf f c.x + f.from_greenwich + f.lam0), c.y) := by
    unfold Gen.engine.finish_angular
    cases h : f.over <;> simp [hg, h]
  rw [e, Prod.mk.injEq] at back
  have b1 := back.1
  change Gen.engine.Classic.forward ⟨f, K, none⟩ c = .ok d at ok
  show Gen.engine.Classic.inverse ⟨f, K, none⟩ d = _
  unfold Gen.engine.Classic.forward at ok
  simp only [num_isNan, num_refuse_infinite, Bool.false_eq_true, or_self, ite_false, hp, bind, Except.bind, pure, Except.pure] at ok
  cases hF : K.forward (lamOf f c.x) c.y with
  | error err => rw [hF] at ok; cases ok
  | ok p =>
    obtain ⟨x, y⟩ := p
    rw [hF] at ok
    cases ok
    have cancel : ∀ w off : ℝ, (f.to_meter * (f.fr_meter * (f.earth.a * w + off)) - off) * f.earth.ra = w := by
      intro w off
      rw [← mul_assoc, hu', one_mul, add_sub_cancel_right, mul_right_comm, ha, one_mul]
    have hI := hk x y hF (cancel x f.x0).symm (cancel y f.y0).symm
    unfold Gen.engine.Classic.inverse
    simp only [num_isNan, num_refuse_infinite, Bool.false_eq_true, or_self, ite_false, num_mul, num_sub, Gen.ellipsoid.Ellipsoid.a',
      Gen.ellipsoid.Ellipsoid.ra', cancel, hI, hg, num_add, bind, Except.bind, pure, Except.pure]
    have hz : f.vto_meter * (f.vfr_meter * (c.z + f.z0)) - f.z0 = c.z := by
      rw [← mul_assoc, hv', one_mul, add_sub_cancel_right]
    obtain ⟨X, Y, z, t⟩ := c
    simp only at b1 hz ⊢
    cases ho : f.over <;> simp only [ho, Bool.false_eq_true, not_false_eq_true, not_true_eq_false, ite_true,
      ite_false] at b1 ⊢ <;> simp only [b1, hz]

/-- Oblique `+proj=laea` on an ellipsoid, from the parameters: longitude and height exactly, latitude within
`1600 |n|^7` when `|n| < 1/100` (Earth ellipsoids). -/
theorem laea_oblique_final (params : Gen.engine.Params) (f : Gen.engine.Frame ℝ) (st : Gen.engine.Step ℝ)
    (hf : Gen.engine.Frame.from_params params = .ok f) (hb : laea.build "laea" params f = .ok (some st))
    (hes : f.earth.es ≠ 0) (hp : 1e-10 ≤ |f.phi0|) (hp' : |f.phi0| < π / 2 - 1e-10) (β₁ : ℝ)
    (hβ₁ : β₁ = Gen.projmath.authalic_forward f.phi0 (sin f.phi0) f.earth.n' f.earth.e (1 - f.earth.es)
      (Gen.projmath.authalic_q 1 f.earth.e (1 - f.earth.es))) (hb1 : |β₁| < π / 2) (hg : f.geoc = false) :
    ∃ o : laea.Laea ℝ, st.forward = (Gen.engine.classic_step f (laea.Laea.toKernel o)).forward ∧ 0 < o.dd ∧
      (|f.earth.n'| < 1 / 100 → ∀ phi, |o.lat phi - phi| ≤ 1600 * |f.earth.n'| ^ 7) ∧
      ∀ c d : Gen.engine.Coord ℝ, |c.x| < π - 1.0e-12 → |c.y| ≤ π / 2 → -π < lamOf f c.x → lamOf f c.x ≤ π →
      |laea.Laea.beta o c.y| < π / 2 →
      1.0e-10 ≤ √((((f.to_meter * d.x - f.x0) * f.earth.ra) / o.dd) ^ 2 +
        (((f.to_meter * d.y - f.y0) * f.earth.ra) * o.dd) ^ 2) →
      st.forward c = .ok d → st.inverse d = .ok { c with y := o.lat c.y } := by
  obtain ⟨v, -, -, -, hu, hv, -, -, hr⟩ := Gen.engine.Frame.from_params_sound params f hf
  have ha : f.earth.a * f.earth.ra = 1 := by rw [mul_comm]; exact v.ra
  have e0 : 0 ≤ f.earth.e := v.e0
  have e1 : f.earth.e < 1 := v.e1
  have hee : f.earth.es = f.earth.e * f.earth.e := by rw [v.es]; ring
  obtain ⟨o, hbo, hm, built, hnn⟩ := laea.build_oblique params f hes hee e0 e1 hp hp' β₁ hβ₁ hb1
  have key : st = Gen.engine.classic_step f (laea.Laea.toKernel o) := by
    rcases hbo with h | h <;> (rw [h] at hb; cases hb; rfl)
  subst key
  have hdd := (built.oblique (Or.inl hm)).2.2.2.1
  refine ⟨o, rfl, hdd, fun h p => ?_, fun c d hx hy h1 h2 hβ far ok => ?_⟩
  · rw [← hnn] at h ⊢
    unfold laea.Laea.lat laea.Laea.beta
    exact Gen.projmath.authalic_round_trip_program h _ _ _ _ _ _
  refine classic_frame f ha hu hv hr hg _ c d _ hx hy ok fun x y hF ex ey => ?_
  exact laea.Laea.ellipsoid_oblique o β₁ built (Or.inl hm) _ _ x y h1 h2 hβ (by rw [ex, ey]; exact far) hF

end ProjModel.Gen.projections.FullO
