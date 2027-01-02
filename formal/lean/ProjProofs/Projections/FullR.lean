import ProjProofs.Core.Infinite
import ProjProofs.Core.EngineFrame
import ProjProofs.Core.Frame
import ProjProofs.Projections.Cea
import ProjModel.Gen.engine.s01
import ProjModel.Gen.projections.cea.s02
import ProjModel.Gen.engine.s03

/-! # Final round trip of the ellipsoidal `cea` -/

set_option linter.all false
set_option linter.deprecated false

namespace ProjModel.Gen.projections.cea

open Real LemmasB

/-- On the ellipsoid the longitude comes back exactly, and the latitude is the authalic inverse of the exact authalic
latitude `asin(q/qp)` of the projected point. -/
theorem Cea.ellipsoid_back (self : Cea ℝ) (lam phi x y : ℝ) (hk : self.k0 ≠ 0) (hs : self.ellips = true)
    (ok : Cea.forward self lam phi = .ok (x, y)) :
    Cea.inverse self x y = .ok (lam, Gen.projmath.authalic_inverse
      (arcsin (Gen.projmath.authalic_q (sin phi) self.e self.one_es / self.qp)) self.n self.e self.es self.one_es
      self.qp) := by
  unfold Cea.forward at ok
  simp only [hs, ite_true] at ok
  num_at ok
  cases ok
  unfold Cea.inverse
  simp only [hs, ite_true]
  num_goal
  have h1 : self.k0 * lam / self.k0 = lam := mul_div_cancel_left₀ _ hk
  have h2 : ∀ q : ℝ, (2 : ℝ) * (1 / 2 * q / self.k0) * self.k0 = q := by
    intro q
    field_simp
  rw [h1, h2]

end ProjModel.Gen.projections.cea

namespace ProjModel.Gen.projections.FullR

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


/-- `+proj=cea` on an ellipsoid, from the parameters: longitude and height exactly, latitude the authalic inverse of
`asin(q(lat)/qp)`. `o` is the step built. -/
theorem cea_ellipsoid_final (params : Gen.engine.Params) (f : Gen.engine.Frame ℝ) (st : Gen.engine.Step ℝ)
    (ts : Option ℝ) (hf : Gen.engine.Frame.from_params params = .ok f)
    (hr : Gen.engine.Params.radians params "lat_ts" = .ok ts) (ht : ∀ t, ts = some t → |t| < π / 2)
    (hb : cea.build "cea" params f = .ok (some st)) (hes : f.earth.es ≠ 0) (hg : f.geoc = false) :
    ∃ o : cea.Cea ℝ, st = Gen.engine.classic_step f (cea.Cea.toKernel o) ∧ o.k0 ≠ 0 ∧ ∀ c d : Gen.engine.Coord ℝ,
      |c.x| < π - 1.0e-12 → |c.y| ≤ π / 2 → st.forward c = .ok d →
      st.inverse d = .ok { c with y := (Gen.projmath.authalic_inverse
        (arcsin (Gen.projmath.authalic_q (sin c.y) o.e o.one_es / o.qp)) o.n o.e o.es o.one_es o.qp) } := by
  obtain ⟨v, hk, -, -, hu, hv, -, -, hrun⟩ := Gen.engine.Frame.from_params_sound params f hf
  have ha : f.earth.a * f.earth.ra = 1 := by rw [mul_comm]; exact v.ra
  have z : ¬ Num.eq (Gen.ellipsoid.Ellipsoid.es' (α := ℝ) f.earth) (0.0 : ℝ) := by
    rw [num_eq]; show ¬ f.earth.es = 0.0
    rw [show (0.0 : ℝ) = 0 by norm_num]; exact hes
  have ell : decide (¬ Num.eq (Gen.ellipsoid.Ellipsoid.es' (α := ℝ) f.earth) (0.0 : ℝ)) = true := decide_eq_true z
  obtain ⟨o, rfl, k0, hs⟩ : ∃ o : cea.Cea ℝ, st = Gen.engine.classic_step f (cea.Cea.toKernel o) ∧ o.k0 ≠ 0 ∧
      o.ellips = true := by
    unfold cea.build at hb
    simp only [ne_eq, not_true_eq_false, ite_false, hr, bind, Except.bind, pure, Except.pure, throw, throwThe,
      MonadExceptOf.throw, ell, ite_true] at hb
    cases ts with
    | none =>
      simp only at hb
      cases hb
      exact ⟨_, rfl, ne_of_gt hk, rfl⟩
    | some t =>
      simp only at hb
      split at hb
      · cases hb
      cases hb
      obtain ⟨l, u⟩ := abs_lt.mp (ht t rfl)
      have hc : 0 < cos t := cos_pos_of_mem_Ioo ⟨l, u⟩
      have es0 : 0 ≤ f.earth.es := by rw [v.es]; positivity
      have es1 : f.earth.es < 1 := by rw [v.es]; nlinarith [v.e0, v.e1]
      have w : 0 < (1.0 : ℝ) - f.earth.es * sin t * sin t := by
        rw [show (1.0 : ℝ) = 1 by norm_num]
        nlinarith [sin_sq_le_one t, sq_nonneg (sin t)]
      exact ⟨_, rfl, ne_of_gt (div_pos hc (sqrt_pos.mpr w)), rfl⟩
  refine ⟨o, rfl, k0, fun c d hx hy ok => ?_⟩
  refine classic_frame f ha hu hv hrun hg _ c d _ hx hy ok fun x y hF _ _ => ?_
  exact cea.Cea.ellipsoid_back o _ _ x y k0 hs hF

end ProjModel.Gen.projections.FullR
