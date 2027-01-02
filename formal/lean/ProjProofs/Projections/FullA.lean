import ProjProofs.Core.Infinite
import ProjProofs.Core.EngineFrame
import ProjProofs.Core.Frame
import ProjProofs.Projections.EllABuild
import ProjProofs.Projections.EllAStere
import ProjProofs.Projections.EllAStereE
import ProjProofs.Projections.Stere
import ProjProofs.Projections.Cass
import ProjModel.Gen.engine.s01
import ProjModel.Gen.engine.s03

/-! # Final round trips: built from parameters, frame included (`gnom`, `cass`, `stere`) -/

set_option linter.all false
set_option linter.deprecated false

namespace ProjModel.Gen.projections.FullA

open Real LemmasB LotC

/-- The longitude a kernel receives: from the prime and central meridians, wrapped unless `+over`. -/
noncomputable def lamOf (f : Gen.engine.Frame ℝ) (lon : ℝ) : ℝ :=
  if f.over then lon - f.from_greenwich - f.lam0 else Gen.angle.adjlon (lon - f.from_greenwich - f.lam0)

/-- The whole classic step around any kernel, in a frame built from parameters without `+geoc`: if the kernel inverse
answers `(lam, phi')` at the point the forward produced, the step inverse answers the input with latitude `phi'`. -/
private theorem classic_full (params : Gen.engine.Params) (f : Gen.engine.Frame ℝ)
    (hf : Gen.engine.Frame.from_params params = .ok f) (hg : f.geoc = false) (K : Gen.engine.Kernel ℝ)
    (c d : Gen.engine.Coord ℝ) (phi' : ℝ) (hx : |c.x| < π - 1.0e-12) (hy : |c.y| ≤ π / 2)
    (ok : (Gen.engine.classic_step f K).forward c = .ok d)
    (hk : ∀ x y, K.forward (lamOf f c.x) c.y = .ok (x, y) → x = (f.to_meter * d.x - f.x0) * f.earth.ra →
      y = (f.to_meter * d.y - f.y0) * f.earth.ra → K.inverse x y = .ok (lamOf f c.x, phi')) :
    (Gen.engine.classic_step f K).inverse d = .ok { c with y := phi' } := by
  obtain ⟨v, -, -, -, hu, hv, -, -, hr⟩ := Gen.engine.Frame.from_params_sound params f hf
  have ha : f.earth.a * f.earth.ra = 1 := by rw [mul_comm]; exact v.ra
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

/-- What a sphere and an ellipsoid of a built frame satisfy. -/
private theorem frame_facts (params : Gen.engine.Params) (f : Gen.engine.Frame ℝ)
    (hf : Gen.engine.Frame.from_params params = .ok f) :
    0 < f.k0 ∧ |f.phi0| ≤ π / 2 ∧ 0 ≤ f.earth.e ∧ f.earth.e < 1 ∧ f.earth.es = f.earth.e * f.earth.e := by
  obtain ⟨v, hk, hp, -⟩ := Gen.engine.Frame.from_params_sound params f hf
  exact ⟨hk, hp, v.e0, v.e1, by rw [v.es, sq]⟩

/-- `+proj=gnom` on a sphere, from the parameters to the coordinates and back. -/
theorem gnom_final (params : Gen.engine.Params) (f : Gen.engine.Frame ℝ) (st : Gen.engine.Step ℝ)
    (hf : Gen.engine.Frame.from_params params = .ok f) (hb : gnom.build "gnom" params f = .ok (some st))
    (hes : f.earth.es = 0) (hg : f.geoc = false) (c d : Gen.engine.Coord ℝ) (hx : |c.x| < π - 1.0e-12)
    (hy : |c.y| < π / 2) (h1 : -π < lamOf f c.x) (h2 : lamOf f c.x ≤ π)
    (far : 1.0e-10 < √(((f.to_meter * d.x - f.x0) * f.earth.ra) ^ 2 + ((f.to_meter * d.y - f.y0) * f.earth.ra) ^ 2))
    (ok : st.forward c = .ok d) : st.inverse d = .ok c := by
  obtain ⟨-, hp, -⟩ := frame_facts params f hf
  obtain ⟨o, hbo, built, -⟩ := gnom.build_built params f hes hp
  rw [hbo] at hb
  cases hb
  refine classic_full params f hf hg _ c d c.y hx hy.le ok fun x y hF ex ey => ?_
  exact gnom.Gnom.round_trip o built _ _ x y h1 h2 hy (by rw [ex, ey]; exact far) hF

/-- `+proj=cass` on a sphere. -/
theorem cass_final (params : Gen.engine.Params) (f : Gen.engine.Frame ℝ) (st : Gen.engine.Step ℝ)
    (hf : Gen.engine.Frame.from_params params = .ok f) (hb : cass.build "cass" params f = .ok (some st))
    (hes : f.earth.es = 0) (hg : f.geoc = false) (c d : Gen.engine.Coord ℝ) (hx : |c.x| < π - 1.0e-12)
    (hy : |c.y| < π / 2) (hl : |lamOf f c.x| < π / 2) (ok : st.forward c = .ok d) : st.inverse d = .ok c := by
  obtain ⟨o, hbo, -, -, hs, -⟩ := cass.build_stores params f
  rw [hbo] at hb
  cases hb
  refine classic_full params f hf hg _ c d c.y hx hy.le ok fun x y hF _ _ => ?_
  exact cass.Cass.sphere_round_trip o (hs hes).1 _ _ x y hl hy hF

/-- `+proj=stere` on a sphere, the four aspects. -/
theorem stere_sphere_final (params : Gen.engine.Params) (f : Gen.engine.Frame ℝ) (st : Gen.engine.Step ℝ)
    (ts : Option ℝ) (hf : Gen.engine.Frame.from_params params = .ok f)
    (hr : Gen.engine.Params.radians params "lat_ts" = .ok ts) (ht : |ts.getD (π / 2)| ≤ π / 2)
    (hb : stere.build "stere" params f = .ok (some st))
    (hes : f.earth.es = 0) (hg : f.geoc = false) (c d : Gen.engine.Coord ℝ) (hx : |c.x| < π - 1.0e-12)
    (hy : |c.y| < π / 2) (h1 : -π < lamOf f c.x) (h2 : lamOf f c.x ≤ π)
    (far : 1.0e-10 < √(((f.to_meter * d.x - f.x0) * f.earth.ra) ^ 2 + ((f.to_meter * d.y - f.y0) * f.earth.ra) ^ 2))
    (ok : st.forward c = .ok d) : st.inverse d = .ok c := by
  obtain ⟨hk, hp, -⟩ := frame_facts params f hf
  obtain ⟨o, hbo, he, ha, -, hob⟩ := stere.build_sphere params f ts hr hes hp hk ht
  rw [hbo] at hb
  cases hb
  refine classic_full params f hf hg _ c d c.y hx hy.le ok fun x y hF ex ey => ?_
  exact stere.Stere.sphere_round_trip o ⟨he, ha, hob⟩ _ _ x y h1 h2 hy (by rw [ex, ey]; exact far) hF

/-- `+proj=stere` on an ellipsoid: longitude and height exactly, latitude within the tolerance of the iteration. -/
theorem stere_ellipsoid_final (params : Gen.engine.Params) (f : Gen.engine.Frame ℝ) (st : Gen.engine.Step ℝ)
    (ts : Option ℝ) (hf : Gen.engine.Frame.from_params params = .ok f)
    (hr : Gen.engine.Params.radians params "lat_ts" = .ok ts) (ht : |ts.getD (π / 2)| ≤ π / 2)
    (hb : stere.build "stere" params f = .ok (some st)) (hes : f.earth.es ≠ 0) (he : f.earth.e ^ 2 ≤ 1 / 51)
    (hq : |f.phi0| ≤ 1e-10 → f.phi0 = 0) (hg : f.geoc = false) (c d : Gen.engine.Coord ℝ)
    (hx : |c.x| < π - 1.0e-12) (hy : |c.y| < π / 2 - 1e-15) (h1 : -π < lamOf f c.x) (h2 : lamOf f c.x ≤ π)
    (anti : cos (lamOf f c.x) ≠ -1)
    (far : 0 < √(((f.to_meter * d.x - f.x0) * f.earth.ra) ^ 2 + ((f.to_meter * d.y - f.y0) * f.earth.ra) ^ 2))
    (ok : st.forward c = .ok d) :
    ∃ phi', st.inverse d = .ok { c with y := phi' } ∧ |phi' - c.y| ≤ 1.1 * f.earth.e ^ 2 * 1e-10 + 3e-21 := by
  obtain ⟨hk, hp, e0, -⟩ := frame_facts params f hf
  obtain ⟨o, χ, hbo, a1, a2, a3, a4, a5, a6, a7, oe⟩ :=
    stere.build_ellipsoid params f ts hr hes e0 he hp hq hk ht
  rw [hbo] at hb
  cases hb
  have hy' : |c.y| ≤ π / 2 := by norm_num at hy; linarith
  have built : o.BuiltEllipsoid χ := ⟨a1, a2, a3, a4, a5, a6, a7⟩
  have core : ∀ x y, stere.Stere.forward o (lamOf f c.x) c.y = .ok (x, y) →
      x = (f.to_meter * d.x - f.x0) * f.earth.ra → y = (f.to_meter * d.y - f.y0) * f.earth.ra →
      ∃ phi', stere.Stere.inverse o x y = .ok (lamOf f c.x, phi') ∧ |phi' - c.y| ≤ 1.1 * o.e ^ 2 * 1e-10 + 3e-21 :=
    fun x y hF ex ey => stere.Stere.ellipsoid_round_trip o χ built _ _ x y h1 h2 hy (by rw [ex, ey]; exact far)
      (fun _ => anti) hF
  change Gen.engine.Classic.forward ⟨f, stere.Stere.toKernel o, none⟩ c = .ok d at ok
  have ok2 := ok
  obtain ⟨-, -, -, -, -, -, -, -, hrun⟩ := Gen.engine.Frame.from_params_sound params f hf
  have hx' : |c.x| < π := by norm_num at hx; linarith
  have hpf : Gen.engine.prepare_forward f c.x c.y = .ok (lamOf f c.x, c.y) :=
    Gen.engine.prepare_forward_ok f c.x c.y hrun hg hx'.le hy'
  unfold Gen.engine.Classic.forward at ok2
  simp only [num_isNan, num_refuse_infinite, Bool.false_eq_true, or_self, ite_false, hpf, bind, Except.bind, pure, Except.pure] at ok2
  cases hF : (stere.Stere.toKernel o).forward (lamOf f c.x) c.y with
  | error err => rw [hF] at ok2; cases ok2
  | ok p =>
    obtain ⟨x, y⟩ := p
    rw [hF] at ok2
    have obtain_xy : x = (f.to_meter * d.x - f.x0) * f.earth.ra ∧ y = (f.to_meter * d.y - f.y0) * f.earth.ra := by
      cases ok2
      obtain ⟨v, -, -, -, hu, -⟩ := Gen.engine.Frame.from_params_sound params f hf
      have ha : f.earth.a * f.earth.ra = 1 := by rw [mul_comm]; exact v.ra
      have hu' : f.to_meter * f.fr_meter = 1 := by rw [mul_comm]; exact hu
      have cancel : ∀ w off : ℝ, (f.to_meter * (f.fr_meter * (f.earth.a * w + off)) - off) * f.earth.ra = w := by
        intro w off
        rw [← mul_assoc, hu', one_mul, add_sub_cancel_right, mul_right_comm, ha, one_mul]
      exact ⟨(cancel x f.x0).symm, (cancel y f.y0).symm⟩
    obtain ⟨phi', hI, hbnd⟩ := core x y hF obtain_xy.1 obtain_xy.2
    refine ⟨phi', classic_full params f hf hg _ c d phi' hx hy' ok fun x' y' hF' ex' ey' => ?_, by rw [← oe]; exact hbnd⟩
    rw [show x' = x by rw [ex', obtain_xy.1], show y' = y by rw [ey', obtain_xy.2]]
    exact hI

end ProjModel.Gen.projections.FullA
