import ProjProofs.Core.Infinite
import ProjProofs.Core.EngineFrame
import ProjProofs.Core.Frame
import ProjProofs.Projections.Omerc
import ProjProofs.Projections.EllAOmerc
import ProjProofs.Projections.Krovak
import ProjProofs.Projections.EllAKrovak
import ProjModel.Gen.engine.s01
import ProjModel.Gen.engine.s03

/-! # Final round trips from parameters: `omerc` and `krovak`, which move the central meridian -/

set_option linter.all false
set_option linter.deprecated false

namespace ProjModel.Gen.projections.FullJ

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

/-- `+proj=omerc`, every way of giving the line: longitude and height exactly, latitude the result of the conformal
latitude iteration. `o` and `lam0` are the constants and the central meridian built. -/
theorem omerc_final (name : String) (params : Gen.engine.Params) (f : Gen.engine.Frame ℝ) (st : Gen.engine.Step ℝ)
    (hf : Gen.engine.Frame.from_params params = .ok f) (hb : omerc.build name params f = .ok (some st))
    (hp : |f.phi0| < π / 2) (hg : f.geoc = false) :
    ∃ o : omerc.Omerc ℝ, ∃ lam0 : ℝ, st = Gen.engine.classic_step { f with lam0 := lam0 } (omerc.Omerc.toKernel o) ∧ o.Built ∧ ∀ (c d : Gen.engine.Coord ℝ) (w phi' : ℝ),
      |c.x| < π - 1.0e-12 → |c.y| < π / 2 → -π < o.b * lamOf { f with lam0 := lam0 } c.x →
      o.b * lamOf { f with lam0 := lam0 } c.x < π → omerc.EPS < |(|c.y| - π / 2)| →
      w = o.e_coef / Gen.projmath.tsfn c.y (sin c.y) o.ecc ^ o.b →
      ¬ |(|1 / 2 * (w - 1 / w) / (1 / 2 * (w + 1 / w))| - 1)| < omerc.EPS →
      Gen.projmath.phi2 (Gen.projmath.tsfn c.y (sin c.y) o.ecc) o.ecc = .ok phi' →
      st.forward c = .ok d → st.inverse d = .ok { c with y := phi' } := by
  obtain ⟨v, hk, -, -, hu, hv, -, -, hr⟩ := Gen.engine.Frame.from_params_sound params f hf
  have ha : f.earth.a * f.earth.ra = 1 := by rw [mul_comm]; exact v.ra
  have es0 : 0 ≤ f.earth.es := by rw [v.es]; positivity
  have es1 : f.earth.es < 1 := by rw [v.es]; nlinarith [v.e0, v.e1]
  obtain ⟨o, lam0, rfl, built⟩ := omerc.build_built name params f es0 es1 hp hk st hb
  refine ⟨o, lam0, rfl, built, fun c d w phi' hx hy h1 h2 off hw pole conv ok => ?_⟩
  refine classic_frame { f with lam0 := lam0 } ha hu hv hr hg _ c d phi' hx hy.le ok fun x y hF _ _ => ?_
  have r := omerc.Omerc.back o built _ _ x y h1 h2 hy off hF w hw pole
  rw [conv] at r
  exact r

/-- `+proj=krovak`, whatever the ellipsoid asked (the step takes the one of Bessel): longitude and height exactly, latitude the
Gauss series applied to the exact conformal latitude. -/
theorem krovak_final (params : Gen.engine.Params)
    (f : Gen.engine.Frame ℝ) (st : Gen.engine.Step ℝ) (hf : Gen.engine.Frame.from_params params = .ok f)
    (hb : krovak.build "krovak" params f = .ok (some st)) (hp : |f.phi0| < π / 2)
    (hg : f.geoc = false) :
    ∃ o : krovak.Krovak ℝ, ∃ lam0 : ℝ, ∃ b : Gen.ellipsoid.Ellipsoid ℝ, b.a = 6377397.155 ∧
      st = Gen.engine.classic_step { f with lam0 := lam0, earth := b, factor_es := b.es', factor_one_es := b.one_es }
        (krovak.Krovak.toKernel o) ∧ ∀ (c d : Gen.engine.Coord ℝ) (u s : ℝ), |c.x| < π - 1.0e-12 →
      |c.y| < π / 2 → |lamOf { f with lam0 := lam0 } c.x * o.alpha| < π →
      u = 2 * (arctan (o.k * tan (c.y / 2 + π / 4) ^ o.alpha /
        ((1 + o.e * sin c.y) / (1 - o.e * sin c.y)) ^ (o.alpha * o.e / 2)) - π / 4) →
      s = arcsin (o.cos_ad * sin u + o.sin_ad * cos u * cos (-lamOf { f with lam0 := lam0 } c.x * o.alpha)) →
      ¬ cos s < 1.0e-12 →
      st.forward c = .ok d → st.inverse d = .ok { c with y :=
        (Gen.projmath.auxlat_convert (2 * arctan (krovak.chi o.e c.y) - π / 2) o.cgb) } := by
  obtain ⟨v, hk, -, -, hu, hv, -, -, hr⟩ := Gen.engine.Frame.from_params_sound params f hf
  obtain ⟨o, lam0, b, vb, hba, hbo, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15⟩ :=
    krovak.build_built "krovak" (Or.inl rfl) params f (fun _ => hp) (fun _ => hk)
  rw [hbo] at hb
  cases hb
  refine ⟨o, lam0, b, hba, rfl, fun c d u s hx hy hva hu' hs off ok => ?_⟩
  refine classic_frame { f with lam0 := lam0, earth := b, factor_es := b.es', factor_one_es := b.one_es }
    (by rw [mul_comm]; exact vb.ra) hu hv hr hg _ c d _ hx hy.le ok fun x y hF _ _ => ?_
  have built : o.Built := ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, ?_⟩
  · exact krovak.Krovak.round_trip o built _ _ x y hy hva u s hu' hs off hF
  · exact Bool.eq_false_iff.mpr fun h => absurd (a15.mp h) (by decide)

end ProjModel.Gen.projections.FullJ
