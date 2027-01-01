import ProjProofs.Projections.FullD
import ProjProofs.Projections.FullJ
import ProjProofs.Projections.FullP
import ProjProofs.Projections.FullR
import ProjProofs.Projections.FullS
import ProjProofs.Projections.FullT
import ProjProofs.Projections.FullW
import ProjProofs.Projections.Z4Kernel

/-! # Conical, cylindrical and oblique projections from their parameters, there and back, for every longitude: `eqdc`, `ccon`, `sterea`,
`somerc`, `omerc`, `krovak`, and `aea`, `cea`, `sinu` on an ellipsoid

Each with any `+lon_0`, `+pm`, `+lon_wrap`, with or without `+over`, no `+geoc`. `Z3Comes` says what comes back. -/

set_option linter.all false
set_option linter.deprecated false

namespace ProjModel.Gen.projections

open Real LemmasB LotC

section

open ProjModel.Gen.projections.aea

/-- `+proj=aea` on an ellipsoid: longitude and height exactly, latitude the authalic inverse. -/
theorem z4_aea_ellipsoid (params : Gen.engine.Params) (f : Gen.engine.Frame ℝ) (st : Gen.engine.Step ℝ)
    (hf : Gen.engine.Frame.from_params params = .ok f) (hb : aea.build params f false = .ok st)
    (hes : f.earth.es ≠ 0) (hg : f.geoc = false) :
    ∃ o : Aea ℝ, st = Gen.engine.classic_step f (Aea.toKernel o) ∧ o.cone_n ≠ 0 ∧ ∀ c d : Gen.engine.Coord ℝ,
      |c.y| ≤ π / 2 → -π < z3_lam f c.x * o.cone_n → z3_lam f c.x * o.cone_n ≤ π →
      |Gen.projmath.authalic_q (sin c.y) o.e o.one_es| ≤ 2 →
      o.c - o.cone_n * Gen.projmath.authalic_q (sin c.y) o.e o.one_es ≠ 0 → st.forward c = .ok d →
      Z3Comes st f c d ((o.lat (Gen.projmath.authalic_q (sin c.y) o.e o.one_es))) := by
  obtain ⟨v, -, -, -, hu, hv, -, -, hr⟩ := Gen.engine.Frame.from_params_sound params f hf
  have ha : f.earth.a * f.earth.ra = 1 := by rw [mul_comm]; exact v.ra
  have hpos : 0 < f.earth.es := lt_of_le_of_ne (by rw [v.es]; positivity) (Ne.symm hes)
  obtain ⟨o, rfl, he, built⟩ := FullP.aea_build_ellipsoid params f st hb hpos
  refine ⟨o, rfl, built.n, fun c d hy h1 h2 hq apex ok => ?_⟩
  refine z3_classic_frame f ha hu hv hr hg _ c d _ hy ok fun x y hF _ _ => ?_
  exact Aea.ellipsoid_round_trip o built he _ _ x y h1 h2 hq apex hF

end

section

open ProjModel.Gen.projections.cea

/-- `+proj=cea` on an ellipsoid: no condition on the longitude. -/
theorem z4_cea_ellipsoid (params : Gen.engine.Params) (f : Gen.engine.Frame ℝ) (st : Gen.engine.Step ℝ)
    (ts : Option ℝ) (hf : Gen.engine.Frame.from_params params = .ok f)
    (hr : Gen.engine.Params.radians params "lat_ts" = .ok ts) (ht : ∀ t, ts = some t → |t| < π / 2)
    (hb : cea.build "cea" params f = .ok (some st)) (hes : f.earth.es ≠ 0) (hg : f.geoc = false) :
    ∃ o : cea.Cea ℝ, st = Gen.engine.classic_step f (cea.Cea.toKernel o) ∧ o.k0 ≠ 0 ∧ ∀ c d : Gen.engine.Coord ℝ,
      |c.y| ≤ π / 2 → st.forward c = .ok d →
      Z3Comes st f c d ((Gen.projmath.authalic_inverse
        (arcsin (Gen.projmath.authalic_q (sin c.y) o.e o.one_es / o.qp)) o.n o.e o.es o.one_es o.qp)) := by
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
  refine ⟨o, rfl, k0, fun c d hy ok => ?_⟩
  refine z3_classic_frame f ha hu hv hrun hg _ c d _ hy ok fun x y hF _ _ => ?_
  exact cea.Cea.ellipsoid_back o _ _ x y k0 hs hF

end

section

open ProjModel.Gen.projections.eqdc

/-- `+proj=eqdc`, sphere or ellipsoid: latitude through the meridian series alone. -/
theorem z4_eqdc (params : Gen.engine.Params) (f : Gen.engine.Frame ℝ) (st : Gen.engine.Step ℝ)
    (hf : Gen.engine.Frame.from_params params = .ok f) (hb : eqdc.build params f = .ok st) (hg : f.geoc = false)
    (hn : |f.earth.n'| ≤ 1 / 100) :
    ∃ o : Eqdc ℝ, st = Gen.engine.classic_step f (Eqdc.toKernel o) ∧ ∀ c d : Gen.engine.Coord ℝ,
      |c.y| ≤ π / 2 → -π < z3_lam f c.x * o.n → z3_lam f c.x * o.n ≤ π →
      0 < (o.c - o.along c.y) * o.n → st.forward c = .ok d →
      Z3Comes st f c d (globe.cap (o.back (o.along c.y))) := by
  obtain ⟨v, -, -, -, hu, hv, -, -, hr⟩ := Gen.engine.Frame.from_params_sound params f hf
  have ha : f.earth.a * f.earth.ra = 1 := by rw [mul_comm]; exact v.ra
  obtain ⟨o, rfl, hm⟩ := FullT.eqdc_is_built params f st hb
  refine ⟨o, rfl, fun c d hy h1 h2 side ok => ?_⟩
  refine z3_classic_frame f ha hu hv hr hg _ c d _ hy ok fun x y hF _ _ => ?_
  exact Eqdc.round_trip o _ _ x y h1 h2 side (FullT.eqdc_near f o hn hm hy) hF

end

section

open ProjModel.Gen.projections.ccon

/-- `+proj=ccon`, either hemisphere for `+lat_1`, on the side of the apex. -/
theorem z4_ccon (params : Gen.engine.Params) (f : Gen.engine.Frame ℝ) (st : Gen.engine.Step ℝ) (lat1 : Option ℝ)
    (hf : Gen.engine.Frame.from_params params = .ok f) (hr : Gen.engine.Params.radians params "lat_1" = .ok lat1)
    (hb : ccon.build "ccon" params f = .ok (some st)) (hs : sin (lat1.getD 0) ≠ 0) (hg : f.geoc = false)
    (c d : Gen.engine.Coord ℝ) (hy : |c.y| ≤ π / 2)
    (h1 : -π < z3_lam f c.x * sin (lat1.getD 0)) (h2 : z3_lam f c.x * sin (lat1.getD 0) ≤ π)
    (hp : |c.y - lat1.getD 0| < π / 2)
    (north : 0 < sin (lat1.getD 0) → tan (c.y - lat1.getD 0) < cos (lat1.getD 0) / sin (lat1.getD 0))
    (south : sin (lat1.getD 0) < 0 → cos (lat1.getD 0) / sin (lat1.getD 0) < tan (c.y - lat1.getD 0))
    (ok : st.forward c = .ok d) : Z3Comes st f c d c.y := by
  have o0 : (0.0 : ℝ) = 0 := by norm_num
  have e : st = Gen.engine.classic_step f (ccon.Ccon.toKernel
      { phi1 := lat1.getD 0, cot_phi1 := cos (lat1.getD 0) / sin (lat1.getD 0), sin_phi1 := sin (lat1.getD 0) }) := by
    unfold ccon.build at hb
    simp only [ne_eq, not_true_eq_false, ite_false, hr, bind, Except.bind, pure, Except.pure, throw, throwThe,
      MonadExceptOf.throw] at hb
    split at hb
    · cases hb
    cases hb
    num_goal
    try simp only [o0]
  subst e
  refine z3_full params f hf hg _ c d c.y hy ok fun x y hF _ _ => ?_
  rcases lt_or_gt_of_ne hs with h | h
  · exact ccon.Ccon.round_trip_south
      { phi1 := lat1.getD 0, cot_phi1 := cos (lat1.getD 0) / sin (lat1.getD 0), sin_phi1 := sin (lat1.getD 0) }
      h _ _ x y h1 h2 hp (south h) hF
  · exact ccon.Ccon.round_trip_north
      { phi1 := lat1.getD 0, cot_phi1 := cos (lat1.getD 0) / sin (lat1.getD 0), sin_phi1 := sin (lat1.getD 0) }
      h _ _ x y h1 h2 hp (north h) hF

end

section

open ProjModel.Gen.projections.sterea

/-- `+proj=sterea`: longitude and height exactly, latitude the Gauss series of the exact conformal latitude. -/
theorem z4_sterea (params : Gen.engine.Params) (f : Gen.engine.Frame ℝ) (st : Gen.engine.Step ℝ)
    (hf : Gen.engine.Frame.from_params params = .ok f) (hb : sterea.build "sterea" params f = .ok (some st))
    (hp : |f.phi0| < π / 2) (hg : f.geoc = false) :
    ∃ o : sterea.Sterea ℝ, st = Gen.engine.classic_step_batch f (sterea.Sterea.toKernel o) default ∧ 0 < o.gauss.c ∧ o.gauss.e = f.earth.e ∧ ∀ c d : Gen.engine.Coord ℝ,
      |c.y| < π / 2 → -π < o.gauss.c * z3_lam f c.x → o.gauss.c * z3_lam f c.x ≤ π →
      0 < √(((f.to_meter * d.x - f.x0) * f.earth.ra) ^ 2 + ((f.to_meter * d.y - f.y0) * f.earth.ra) ^ 2) →
      st.forward c = .ok d → Z3Comes st f c d ((
        Gen.projmath.auxlat_convert (2 * arctan (krovak.chi o.gauss.e c.y) - π / 2) o.gauss.cgb)) := by
  obtain ⟨hk, -, e0, e1, -⟩ := z3_frame_facts params f hf
  obtain ⟨o, χ, hbo, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, oe, -⟩ :=
    sterea.build_built params f e0 e1 hp hk
  rw [hbo] at hb
  cases hb
  refine ⟨o, rfl, a1, oe, fun c d hy h1 h2 far ok => ?_⟩
  have built : o.Built χ := ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11⟩
  refine z3_full params f hf hg _ c d _ hy.le ok fun x y hF ex ey => ?_
  exact sterea.Sterea.round_trip o χ built _ _ x y h1 h2 hy (by rw [ex, ey]; exact far) hF

end

section

open ProjModel.Gen.projections.omerc

/-- `+proj=omerc`, every way of giving the line: longitude and height exactly, latitude the result of the conformal latitude iteration.
`lam0` is the central meridian built. -/
theorem z4_omerc (name : String) (params : Gen.engine.Params) (f : Gen.engine.Frame ℝ) (st : Gen.engine.Step ℝ)
    (hf : Gen.engine.Frame.from_params params = .ok f) (hb : omerc.build name params f = .ok (some st))
    (hp : |f.phi0| < π / 2) (hg : f.geoc = false) :
    ∃ o : omerc.Omerc ℝ, ∃ lam0 : ℝ, st = Gen.engine.classic_step { f with lam0 := lam0 } (omerc.Omerc.toKernel o) ∧ o.Built ∧ ∀ (c d : Gen.engine.Coord ℝ) (w phi' : ℝ),
      |c.y| < π / 2 → -π < o.b * z3_lam { f with lam0 := lam0 } c.x →
      o.b * z3_lam { f with lam0 := lam0 } c.x < π → omerc.EPS < |(|c.y| - π / 2)| →
      w = o.e_coef / Gen.projmath.tsfn c.y (sin c.y) o.ecc ^ o.b →
      ¬ |(|1 / 2 * (w - 1 / w) / (1 / 2 * (w + 1 / w))| - 1)| < omerc.EPS →
      Gen.projmath.phi2 (Gen.projmath.tsfn c.y (sin c.y) o.ecc) o.ecc = .ok phi' →
      st.forward c = .ok d → Z3Comes st { f with lam0 := lam0 } c d (phi') := by
  obtain ⟨v, hk, -, -, hu, hv, -, -, hr⟩ := Gen.engine.Frame.from_params_sound params f hf
  have ha : f.earth.a * f.earth.ra = 1 := by rw [mul_comm]; exact v.ra
  have es0 : 0 ≤ f.earth.es := by rw [v.es]; positivity
  have es1 : f.earth.es < 1 := by rw [v.es]; nlinarith [v.e0, v.e1]
  obtain ⟨o, lam0, rfl, built⟩ := omerc.build_built name params f es0 es1 hp hk st hb
  refine ⟨o, lam0, rfl, built, fun c d w phi' hy h1 h2 off hw pole conv ok => ?_⟩
  refine z3_classic_frame { f with lam0 := lam0 } ha hu hv hr hg _ c d phi' hy.le ok fun x y hF _ _ => ?_
  have r := omerc.Omerc.back o built _ _ x y h1 h2 hy off hF w hw pole
  rw [conv] at r
  exact r

end

section

open ProjModel.Gen.projections.krovak

/-- `+proj=krovak`, whatever the ellipsoid asked (the step takes the one of Bessel): latitude the Gauss series of the exact conformal
latitude. -/
theorem z4_krovak (params : Gen.engine.Params)
    (f : Gen.engine.Frame ℝ) (st : Gen.engine.Step ℝ) (hf : Gen.engine.Frame.from_params params = .ok f)
    (hb : krovak.build "krovak" params f = .ok (some st)) (hp : |f.phi0| < π / 2)
    (hg : f.geoc = false) :
    ∃ o : krovak.Krovak ℝ, ∃ lam0 : ℝ, ∃ b : Gen.ellipsoid.Ellipsoid ℝ, b.a = 6377397.155 ∧
      st = Gen.engine.classic_step { f with lam0 := lam0, earth := b, factor_es := b.es', factor_one_es := b.one_es }
        (krovak.Krovak.toKernel o) ∧ ∀ (c d : Gen.engine.Coord ℝ) (u s : ℝ), |c.y| < π / 2 → |z3_lam { f with lam0 := lam0 } c.x * o.alpha| < π →
      u = 2 * (arctan (o.k * tan (c.y / 2 + π / 4) ^ o.alpha /
        ((1 + o.e * sin c.y) / (1 - o.e * sin c.y)) ^ (o.alpha * o.e / 2)) - π / 4) →
      s = arcsin (o.cos_ad * sin u + o.sin_ad * cos u * cos (-z3_lam { f with lam0 := lam0 } c.x * o.alpha)) →
      ¬ cos s < 1.0e-12 →
      st.forward c = .ok d → Z3Comes st { f with lam0 := lam0 } c d ((Gen.projmath.auxlat_convert (2 * arctan (krovak.chi o.e c.y) - π / 2) o.cgb)) := by
  obtain ⟨v, hk, -, -, hu, hv, -, -, hr⟩ := Gen.engine.Frame.from_params_sound params f hf
  obtain ⟨o, lam0, b, vb, hba, hbo, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15⟩ :=
    krovak.build_built "krovak" (Or.inl rfl) params f (fun _ => hp) (fun _ => hk)
  rw [hbo] at hb
  cases hb
  refine ⟨o, lam0, b, hba, rfl, fun c d u s hy hva hu' hs off ok => ?_⟩
  refine z3_classic_frame { f with lam0 := lam0, earth := b, factor_es := b.es', factor_one_es := b.one_es }
    (by rw [mul_comm]; exact vb.ra) hu hv hr hg _ c d _ hy.le ok fun x y hF _ _ => ?_
  have built : o.Built := ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, ?_⟩
  · exact krovak.Krovak.round_trip o built _ _ x y hy hva u s hu' hs off hF
  · exact Bool.eq_false_iff.mpr fun h => absurd (a15.mp h) (by decide)

end

section

open ProjModel.Gen.projections.ellip

/-- `+proj=somerc`, whenever its iteration answers: longitude and height exactly, latitude where the isometric latitude is undone to 1e-10. -/
theorem z4_somerc (params : Gen.engine.Params) (f : Gen.engine.Frame ℝ) (st : Gen.engine.Step ℝ)
    (hf : Gen.engine.Frame.from_params params = .ok f) (hb : ellip.build "somerc" params f = .ok (some st))
    (hp : |f.phi0| < π / 2) (hg : f.geoc = false) :
    ∃ o : ellip.Somerc ℝ, st = Gen.engine.classic_step_batch f (ellip.Somerc.toKernel o) default ∧
      ∀ (c d : Gen.engine.Coord ℝ) (lam' phi' : ℝ), |c.y| ≤ π / 2 →
      -π < o.c * z3_lam f c.x ∧ o.c * z3_lam f c.x ≤ π →
      |o.cosp0 * sin (2 * arctan (exp (o.c * ellip.iso o.e o.hlf_e c.y + o.k)) - π / 2) -
        o.sinp0 * cos (2 * arctan (exp (o.c * ellip.iso o.e o.hlf_e c.y + o.k)) - π / 2) * cos (o.c * z3_lam f c.x)| < 1 →
      st.forward c = .ok d →
      ellip.Somerc.inverse o ((f.to_meter * d.x - f.x0) * f.earth.ra) ((f.to_meter * d.y - f.y0) * f.earth.ra) =
        .ok (lam', phi') →
      Z3Comes st f c d phi' ∧ ∃ z, |phi' - z| < 1.0e-10 ∧
        |(ellip.iso o.e o.hlf_e z - ellip.iso o.e o.hlf_e c.y) *
          (1 - o.e * sin z * (o.e * sin z)) * cos z * o.rone_es| < 1.0e-10 := by
  obtain ⟨v, hk, -, -, hu, hv, -, -, hrun⟩ := Gen.engine.Frame.from_params_sound params f hf
  have ha : f.earth.a * f.earth.ra = 1 := by rw [mul_comm]; exact v.ra
  have es0 : 0 ≤ f.earth.es := by rw [v.es]; positivity
  have es1 : f.earth.es < 1 := by rw [v.es]; nlinarith [v.e0, v.e1]
  obtain ⟨o, rfl, hc, hkr, hrot⟩ := ellip.somerc_built params f st es0 es1 v.e0 v.e1 hk hp hb
  refine ⟨o, rfl, fun c d lam' phi' hy hl front ok inv => ?_⟩
  have main : ∀ x y, ellip.Somerc.forward o (z3_lam f c.x) c.y = .ok (x, y) →
      x = (f.to_meter * d.x - f.x0) * f.earth.ra → y = (f.to_meter * d.y - f.y0) * f.earth.ra →
      ellip.Somerc.inverse o x y = .ok (z3_lam f c.x, phi') ∧ ∃ z, |phi' - z| < 1.0e-10 ∧
        |(ellip.iso o.e o.hlf_e z - ellip.iso o.e o.hlf_e c.y) *
          (1 - o.e * sin z * (o.e * sin z)) * cos z * o.rone_es| < 1.0e-10 := by
    intro x y hF ex ey
    have inv' : ellip.Somerc.inverse o x y = .ok (lam', phi') := by rw [ex, ey]; exact inv
    obtain ⟨e1, rest⟩ := ellip.Somerc.round_trip o _ _ x y lam' phi' hc hkr hrot hl hF front inv'
    exact ⟨by rw [inv', e1], rest⟩
  have r := main _ _ (z4_drawn f ha hu hrun hg _ c d hy ok) rfl rfl
  refine ⟨z3_classic_frame f ha hu hv hrun hg _ c d phi' hy ok fun x y _ ex ey => ?_, r.2⟩
  rw [ex, ey]; exact r.1

end

end ProjModel.Gen.projections
