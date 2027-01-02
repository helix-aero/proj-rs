import ProjProofs.Core.Infinite
import ProjProofs.Core.EngineFrame
import ProjProofs.Core.Frame
import ProjProofs.Projections.Nsper
import ProjProofs.Projections.Ocea
import ProjProofs.Projections.Lagrng
import ProjProofs.Projections.Bonne
import ProjModel.Gen.engine.s01
import ProjModel.Gen.projections.nsper.s02
import ProjModel.Gen.projections.ocea.s02
import ProjModel.Gen.projections.lagrng.s02
import ProjModel.Gen.projections.bonne.s02
import ProjModel.Gen.engine.s03

/-! # Final round trips from the parameters: `nsper`, `ocea`, `lagrng`, spherical `bonne` -/

set_option linter.all false
set_option linter.deprecated false

namespace ProjModel.Gen.projections.FullX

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

private theorem from_frame (params : Gen.engine.Params) (f : Gen.engine.Frame ℝ)
    (hf : Gen.engine.Frame.from_params params = .ok f) (hg : f.geoc = false) (K : Gen.engine.Kernel ℝ)
    (c d : Gen.engine.Coord ℝ) (phi' : ℝ) (hx : |c.x| < π - 1.0e-12) (hy : |c.y| ≤ π / 2)
    (ok : (Gen.engine.classic_step f K).forward c = .ok d)
    (hk : ∀ x y, K.forward (lamOf f c.x) c.y = .ok (x, y) → K.inverse x y = .ok (lamOf f c.x, phi')) :
    (Gen.engine.classic_step f K).inverse d = .ok { c with y := phi' } := by
  obtain ⟨v, -, -, -, hu, hv, -, -, hr⟩ := Gen.engine.Frame.from_params_sound params f hf
  have ha : f.earth.a * f.earth.ra = 1 := by rw [mul_comm]; exact v.ra
  exact classic_frame f ha hu hv hr hg K c d phi' hx hy ok fun x y hF _ _ => hk x y hF

/-- A successful `+proj=nsper` without `+ellipsoidal` satisfies `NsPer.Built`, without tilt. -/
theorem nsper_built (params : Gen.engine.Params) (f : Gen.engine.Frame ℝ) (st : Gen.engine.Step ℝ)
    (hp : |f.phi0| ≤ π / 2) (hs : Gen.engine.Params.flag (α := ℝ) params "ellipsoidal" = false) (hb : nsper.build "nsper" params f = .ok (some st)) :
    ∃ o : nsper.NsPer ℝ, st = Gen.engine.classic_step f (nsper.NsPer.toKernel o) ∧ o.Built ∧ o.tilt = false := by
  have o0 : (0.0 : ℝ) = 0 := by norm_num
  have o1 : (1.0 : ℝ) = 1 := by norm_num
  unfold nsper.build at hb
  simp only [bind, Except.bind, pure, Except.pure, hs, Bool.false_eq_true, ite_false] at hb
  split at hb
  · cases hb
  rename_i v hv
  split at hb
  · cases hb
  rename_i s hs
  cases hb
  unfold nsper.finish at hs
  simp only [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at hs
  rw [ite_eq_iff] at hs
  rcases hs with ⟨-, h⟩ | ⟨hn, h⟩
  · cases h
  cases h
  rw [not_or, not_le] at hn
  have hpos := hn.1
  try rw [o0] at hpos
  refine ⟨_, rfl, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, rfl⟩
  · show 0 < v.getD 0.0 / f.earth.a'
    rw [o0]; exact hpos
  · show (1.0 : ℝ) + _ = _; rw [o1]
  · show (1.0 : ℝ) / _ = _; rw [o1]
  · show (_ + (1.0 : ℝ)) / _ = _; rw [o1]
  · show (1.0 : ℝ) / _ = _; rw [o1]
  · dsimp only
    num_goal
    try simp only [fracPi2_real]
    intro hm
    split at hm
    · split at hm <;> cases hm
    rename_i h1
    split at hm
    · cases hm
    rename_i h2
    have hlt : |f.phi0| < π / 2 := by
      refine lt_of_le_of_ne hp fun h => h1 ?_
      rw [h, sub_self, abs_zero]
      show (0 : ℝ) < 1.0e-10
      norm_num
    refine ⟨hlt, ?_, ?_⟩ <;> simp [h1, h2]

/-- `+proj=nsper` without `+ellipsoidal`, from the parameters, away from the centre of the view. -/
theorem nsper_final (params : Gen.engine.Params) (f : Gen.engine.Frame ℝ) (st : Gen.engine.Step ℝ)
    (hf : Gen.engine.Frame.from_params params = .ok f) (hb : nsper.build "nsper" params f = .ok (some st))
    (hs : Gen.engine.Params.flag (α := ℝ) params "ellipsoidal" = false) (hg : f.geoc = false) (c d : Gen.engine.Coord ℝ) (hx : |c.x| < π - 1.0e-12) (hy : |c.y| < π / 2)
    (h1 : -π < lamOf f c.x) (h2 : lamOf f c.x ≤ π)
    (far : nsper.EPS10 < √(((f.to_meter * d.x - f.x0) * f.earth.ra) ^ 2 + ((f.to_meter * d.y - f.y0) * f.earth.ra) ^ 2))
    (ok : st.forward c = .ok d) : st.inverse d = .ok c := by
  obtain ⟨v, -, hp, -, hu, hv, -, -, hr⟩ := Gen.engine.Frame.from_params_sound params f hf
  have ha : f.earth.a * f.earth.ra = 1 := by rw [mul_comm]; exact v.ra
  obtain ⟨o, rfl, built, tilt⟩ := nsper_built params f st hp hs hb
  refine classic_frame f ha hu hv hr hg _ c d c.y hx hy.le ok fun x y hF ex ey => ?_
  exact nsper.NsPer.round_trip o built tilt _ _ x y h1 h2 hy (by rw [ex, ey]; exact far) hF

/-- A successful `+proj=ocea` has `rok`, `rtk` nonzero and a unit pole; it moves the central meridian. -/
theorem ocea_built (params : Gen.engine.Params) (f : Gen.engine.Frame ℝ) (st : Gen.engine.Step ℝ)
    (hk : f.k0 ≠ 0) (hb : ocea.build "ocea" params f = .ok (some st)) :
    ∃ (o : ocea.Ocea ℝ) (l : ℝ), st = Gen.engine.classic_step { f with lam0 := l } (ocea.Ocea.toKernel o) ∧
      o.rok ≠ 0 ∧ o.rtk ≠ 0 ∧ o.sinphi ^ 2 + o.cosphi ^ 2 = 1 := by
  have o1 : (1.0 : ℝ) = 1 := by norm_num
  unfold ocea.build at hb
  simp only [ne_eq, not_true_eq_false, ite_false, bind, Except.bind, pure, Except.pure] at hb
  repeat' split at hb
  all_goals first
    | (cases hb; done)
    | (cases hb
       refine ⟨_, _, rfl, ?_, hk, sin_sq_add_cos_sq _⟩
       show (1.0 : ℝ) / f.k0 ≠ 0
       rw [o1]; exact one_div_ne_zero hk)

/-- `+proj=ocea` from the parameters. `l` is the central meridian built. -/
theorem ocea_final (params : Gen.engine.Params) (f : Gen.engine.Frame ℝ) (st : Gen.engine.Step ℝ)
    (hf : Gen.engine.Frame.from_params params = .ok f) (hb : ocea.build "ocea" params f = .ok (some st))
    (hg : f.geoc = false) :
    ∃ (o : ocea.Ocea ℝ) (l : ℝ), st = Gen.engine.classic_step { f with lam0 := l } (ocea.Ocea.toKernel o) ∧
      ∀ c d : Gen.engine.Coord ℝ, |c.x| < π - 1.0e-12 → |c.y| < π / 2 → |lamOf { f with lam0 := l } c.x| < π →
      cos (lamOf { f with lam0 := l } c.x) ≠ 0 → st.forward c = .ok d → st.inverse d = .ok c := by
  obtain ⟨v, hk, -, -, hu, hv, -, -, hr⟩ := Gen.engine.Frame.from_params_sound params f hf
  have ha : f.earth.a * f.earth.ra = 1 := by rw [mul_comm]; exact v.ra
  obtain ⟨o, l, rfl, a1, a2, a3⟩ := ocea_built params f st (ne_of_gt hk) hb
  refine ⟨o, l, rfl, fun c d hx hy hl hc ok => ?_⟩
  refine classic_frame { f with lam0 := l } ha hu hv hr hg _ c d c.y hx hy.le ok fun x y hF _ _ => ?_
  exact ocea.Ocea.round_trip o _ _ x y a1 a2 a3 hy hl hc hF

/-- A successful `+proj=lagrng` satisfies the relations `Lagrange.round_trip` asks for. -/
theorem lagrng_built (params : Gen.engine.Params) (f : Gen.engine.Frame ℝ) (st : Gen.engine.Step ℝ)
    (hb : lagrng.build "lagrng" params f = .ok (some st)) :
    ∃ o : lagrng.Lagrange ℝ, st = Gen.engine.classic_step f (lagrng.Lagrange.toKernel o) ∧ 0 < o.w ∧
      o.rw = 1 / o.w ∧ o.hrw = 1 / 2 * o.rw ∧ o.hw = 1 / 2 * o.w ∧ 0 < o.a1 ∧ o.a2 = o.a1 * o.a1 := by
  have o0 : (0.0 : ℝ) = 0 := by norm_num
  have o1 : (1.0 : ℝ) = 1 := by norm_num
  have oh : (0.5 : ℝ) = 1 / 2 := by norm_num
  unfold lagrng.build at hb
  simp only [ne_eq, not_true_eq_false, ite_false, bind, Except.bind, pure, Except.pure, throw, throwThe,
    MonadExceptOf.throw] at hb
  split at hb
  · cases hb
  rename_i wv hw
  split at hb
  · cases hb
  rename_i hwpos
  split at hb
  · cases hb
  rename_i lat hlat
  split at hb
  · cases hb
  rename_i htol
  cases hb
  num_at htol
  have hs : |sin (lat.getD 0)| < 1 := by
    refine lt_of_le_of_ne (abs_sin_le_one _) fun h => htol ?_
    rw [h, sub_self, abs_zero]
    show (0 : ℝ) < lagrng.TOL
    unfold lagrng.TOL
    norm_num
  obtain ⟨s1, s2⟩ := abs_lt.mp hs
  refine ⟨_, rfl, ?_, ?_, ?_, ?_, ?_, rfl⟩
  · exact lt_of_not_ge fun h => hwpos (by rw [o0]; exact h)
  · show (1.0 : ℝ) / _ = _; rw [o1]
  · show (0.5 : ℝ) * ((1.0 : ℝ) / _) = 1 / 2 * ((1.0 : ℝ) / _); rw [oh]
  · show (0.5 : ℝ) * _ = _; rw [oh]
  · dsimp only
    num_goal
    try rw [o1]
    try rw [o0]
    exact rpow_pos_of_pos (div_pos (by linarith) (by linarith)) _

/-- `+proj=lagrng` from the parameters. -/
theorem lagrng_final (params : Gen.engine.Params) (f : Gen.engine.Frame ℝ) (st : Gen.engine.Step ℝ)
    (hf : Gen.engine.Frame.from_params params = .ok f) (hb : lagrng.build "lagrng" params f = .ok (some st))
    (hg : f.geoc = false) :
    ∃ o : lagrng.Lagrange ℝ, st = Gen.engine.classic_step f (lagrng.Lagrange.toKernel o) ∧
      ∀ (c d : Gen.engine.Coord ℝ), |c.x| < π - 1.0e-12 → |c.y| < π / 2 → lagrng.TOL ≤ |(|sin c.y| - 1)| →
      |lamOf f c.x * o.rw| < π → st.forward c = .ok d →
      lagrng.TOL ≤ |(|(f.to_meter * d.y - f.y0) * f.earth.ra| - 2)| →
      lagrng.TOL ≤ |(2 + (f.to_meter * d.y - f.y0) * f.earth.ra) * (2 - (f.to_meter * d.y - f.y0) * f.earth.ra) -
        ((f.to_meter * d.x - f.x0) * f.earth.ra) * ((f.to_meter * d.x - f.x0) * f.earth.ra)| →
      st.inverse d = .ok c := by
  obtain ⟨o, rfl, a1, a2, a3, a4, a5, a6⟩ := lagrng_built params f st hb
  refine ⟨o, rfl, fun c d hx hy h1 hl ok hY hC => ?_⟩
  obtain ⟨v, -, -, -, hu, hv, -, -, hr⟩ := Gen.engine.Frame.from_params_sound params f hf
  have ha : f.earth.a * f.earth.ra = 1 := by rw [mul_comm]; exact v.ra
  refine classic_frame f ha hu hv hr hg _ c d c.y hx hy.le ok fun x y hF ex ey => ?_
  exact lagrng.Lagrange.round_trip o _ _ x y a1 a2 a3 a4 a5 a6 hy h1 hl hF (by rw [ey]; exact hY)
    (by rw [ex, ey]; exact hC)

/-- `+proj=bonne` on a sphere, from the parameters. `o` is the step built. -/
theorem bonne_sphere_final (params : Gen.engine.Params) (f : Gen.engine.Frame ℝ) (st : Gen.engine.Step ℝ)
    (hf : Gen.engine.Frame.from_params params = .ok f) (hb : bonne.build params f = .ok st)
    (hes : f.earth.es = 0) (hg : f.geoc = false) :
    ∃ o : bonne.Bonne ℝ, st = Gen.engine.classic_step f (bonne.Bonne.toKernel o) ∧
      ∀ (c d : Gen.engine.Coord ℝ), |c.x| < π - 1.0e-12 → |c.y| < π / 2 - bonne.EPS10 →
      0 < (o.am1 + o.phi1 - c.y) * o.phi1 → bonne.EPS10 < |o.am1 + o.phi1 - c.y| →
      -π < lamOf f c.x * cos c.y / (o.am1 + o.phi1 - c.y) → lamOf f c.x * cos c.y / (o.am1 + o.phi1 - c.y) ≤ π →
      st.forward c = .ok d → st.inverse d = .ok c := by
  have z : Num.eq (Gen.ellipsoid.Ellipsoid.es' (α := ℝ) f.earth) (0.0 : ℝ) := by
    rw [num_eq]; show f.earth.es = 0.0; rw [hes]; norm_num
  obtain ⟨o, rfl, hm, he⟩ : ∃ o : bonne.Bonne ℝ, st = Gen.engine.classic_step f (bonne.Bonne.toKernel o) ∧
      o.meridian = none ∧ o.es = 0 := by
    unfold bonne.build at hb
    simp only [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw, z, ite_true] at hb
    split at hb
    · cases hb
    split at hb
    · cases hb
    cases hb
    exact ⟨_, rfl, rfl, hes⟩
  refine ⟨o, rfl, fun c d hx hy side far h1 h2 ok => ?_⟩
  obtain ⟨v, -, -, -, hu, hv, -, -, hr⟩ := Gen.engine.Frame.from_params_sound params f hf
  have ha : f.earth.a * f.earth.ra = 1 := by rw [mul_comm]; exact v.ra
  have hy' : |c.y| ≤ π / 2 := by
    have : (0 : ℝ) < bonne.EPS10 := by show (0 : ℝ) < 1.0e-10; norm_num
    linarith
  refine classic_frame f ha hu hv hr hg _ c d c.y hx hy' ok fun x y hF _ _ => ?_
  exact bonne.Bonne.sphere_round_trip o hm he _ _ x y side far h1 h2 hy hF

end ProjModel.Gen.projections.FullX
