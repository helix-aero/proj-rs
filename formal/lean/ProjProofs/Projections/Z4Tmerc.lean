import ProjProofs.Core.ChainUtm
import ProjProofs.Core.EngineSphereTmerc
import ProjProofs.Projections.FullM
import ProjProofs.Projections.Z4Kernel

/-! # `tmerc`, `etmerc` and `utm` with the exact algorithm, and `tmerc` on a sphere, there and back, for every longitude -/

set_option linter.all false
set_option linter.deprecated false

namespace ProjModel

open LotC Real Gen Gen.engine

/-- Within `0.09` rad of the central meridian and `1.5` rad of latitude: the height and the time come back exactly, the latitude within
`1e-13` rad, the longitude within `1e-13` rad of itself up to `k` whole turns. With `+over`, `k = 0`; without it, what comes back is in the turn
around 0. -/
def Z4Near (st : Step ℝ) (f : Frame ℝ) (c d : Coord ℝ) : Prop :=
  ∃ (x' phi' : ℝ) (k : ℤ), st.inverse d = .ok { c with x := x', y := phi' } ∧ |x' - (c.x + 2 * π * k)| ≤ 1 / 10000000000000 ∧
    |phi' - c.y| ≤ 1 / 10000000000000 ∧ (f.over = true → k = 0) ∧ (f.over = false → |x'| < π + 1.0e-12)

/-- The step that the exact algorithm gives, in any frame without `+geoc`: any `+lon_0`, `+pm`, `+lon_wrap`, with or without `+over`. -/
theorem z4_classic_tmerc (f : Frame ℝ) (ha : f.earth.a * f.earth.ra = 1) (hn : |f.earth.n'| ≤ 1 / 500) (hk : f.k0 ≠ 0)
    (hu : f.fr_meter * f.to_meter = 1) (hv : f.vfr_meter * f.vto_meter = 1) (hr : f.prepare = .Run) (hg : f.geoc = false)
    (c d : Coord ℝ) (hy : |c.y| ≤ 3 / 2) (hl : |z3_lam f c.x| ≤ 9 / 100) (ok : (classic_tmerc f).forward c = .ok d) :
    Z4Near (classic_tmerc f) f c d := by
  have hpi := Real.pi_gt_d4
  have hy' : |c.y| ≤ π / 2 := hy.trans (by linarith)
  obtain ⟨X, Y, lam', phi', f1, f2, e1, e2⟩ :=
    TmercOff.exact_round_trip f.earth 0.0 f.phi0 f.k0 0.0 0.0 hk hn (z3_lam f c.x) c.y hl hy
  obtain ⟨K, hK⟩ : ∃ K, K = tmerc.Tmerc.from_radians f.earth 0.0 f.phi0 f.k0 0.0 0.0 := ⟨_, rfl⟩
  have ok' : (classic_step f K.toKernel).forward c = .ok d := by rw [hK]; exact ok
  rw [← hK] at f1 f2
  have kf : K.toKernel.forward (z3_lam f c.x) c.y = .ok (X, Y) := by
    show Except.mapError _ (tmerc.Tmerc.fwd_unit K _ c.y) = _
    rw [f1]; rfl
  have ki : K.toKernel.inverse X Y = .ok (lam', phi') := by
    show Except.mapError _ (tmerc.Tmerc.inv_unit K X Y) = _
    rw [f2]; rfl
  have dr := z4_drawn f ha hu hr hg K.toKernel c d hy' ok'
  rw [kf] at dr
  simp only [Except.ok.injEq, Prod.mk.injEq] at dr
  have hp := z3_entered hr hg hy' ok'
  have hv' : f.vto_meter * f.vfr_meter = 1 := by rw [mul_comm]; exact hv
  have hz : f.vto_meter * d.z - f.z0 = c.z ∧ d.t = c.t := by
    have ok2 : Classic.forward ⟨f, K.toKernel, none⟩ c = .ok d := ok'
    unfold Classic.forward at ok2
    simp only [num_isNan, num_refuse_infinite, Bool.false_eq_true, or_self, ite_false, hp, kf, bind, Except.bind, pure, Except.pure] at ok2
    cases ok2
    exact ⟨by simp only [num_mul, num_add]; rw [← mul_assoc, hv', one_mul, add_sub_cancel_right], rfl⟩
  have inv : (classic_tmerc f).inverse d = .ok { c with
      x := if f.over = true then lam' + f.from_greenwich + f.lam0 else angle.adjlon (lam' + f.from_greenwich + f.lam0), y := phi' } := by
    have : (classic_tmerc f).inverse d = Classic.inverse ⟨f, K.toKernel, none⟩ d := by rw [hK]; rfl
    rw [this]
    unfold Classic.inverse
    simp only [num_isNan, num_refuse_infinite, Bool.false_eq_true, or_self, ite_false, num_mul, num_sub, Gen.ellipsoid.Ellipsoid.ra', ← dr.1, ← dr.2,
      ki, hg, num_add, bind, Except.bind, pure, Except.pure, hz.1, hz.2]
    cases ho : f.over <;> simp [ho]
  by_cases ho : f.over = true
  · refine ⟨_, _, 0, inv, ?_, e2, fun _ => rfl, fun h => absurd ho (by simp [h])⟩
    have l : z3_lam f c.x = c.x - f.from_greenwich - f.lam0 := by simp [z3_lam, ho]
    rw [if_pos ho, show lam' + f.from_greenwich + f.lam0 - (c.x + 2 * π * ((0 : ℤ) : ℝ)) = lam' - z3_lam f c.x by rw [l]; push_cast; ring]
    exact e1
  · obtain ⟨j, hj⟩ : ∃ j : ℤ, z3_lam f c.x = c.x - f.from_greenwich - f.lam0 + 2 * π * j := by
      unfold z3_lam
      rw [if_neg ho]
      obtain ⟨a, h1⟩ := angle.adjlon_congr ((if π < |c.x| then angle.adjlon c.x else c.x) - f.from_greenwich - f.lam0)
      obtain ⟨b, h2⟩ := angle.adjlon_congr c.x
      by_cases p : π < |c.x|
      · rw [if_pos p] at h1 ⊢; exact ⟨-a - b, by rw [h1, h2]; push_cast; ring⟩
      · rw [if_neg p] at h1 ⊢; exact ⟨-a, by rw [h1]; push_cast; ring⟩
    obtain ⟨m, hm⟩ := angle.adjlon_congr (lam' + f.from_greenwich + f.lam0)
    refine ⟨_, _, j - m, inv, ?_, e2, fun h => absurd h ho, fun _ => by rw [if_neg ho]; exact angle.adjlon_range _⟩
    rw [if_neg ho, show angle.adjlon (lam' + f.from_greenwich + f.lam0) - (c.x + 2 * π * ((j - m : ℤ) : ℝ)) = lam' - z3_lam f c.x by
      rw [hm, hj]; push_cast; ring]
    exact e1

/-- `+proj=etmerc` from the parameters. -/
theorem z4_etmerc (params : Params) (f : Frame ℝ) (st : Step ℝ) (hf : Frame.from_params params = .ok f)
    (hb : build_etmerc params f = .ok st) (hn : |f.earth.n'| ≤ 1 / 500) (hg : f.geoc = false) (c d : Coord ℝ) (hy : |c.y| ≤ 3 / 2)
    (hl : |z3_lam f c.x| ≤ 9 / 100) (ok : st.forward c = .ok d) : Z4Near st f c d := by
  obtain ⟨v, hk, -, -, hu, hv, -, -, hr⟩ := Frame.from_params_sound params f hf
  unfold build_etmerc at hb
  simp only [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at hb
  split at hb
  · cases hb
  cases hb
  exact z4_classic_tmerc f (by rw [mul_comm]; exact v.ra) hn (ne_of_gt hk) hu hv hr hg c d hy hl ok

/-- `+proj=tmerc +algo=exact` on an ellipsoid, from the parameters. -/
theorem z4_tmerc (params : Params) (f : Frame ℝ) (st : Step ℝ) (hf : Frame.from_params params = .ok f)
    (hb : build_tmerc params f = .ok st) (ha : tmerc_algo (α := ℝ) params = .ok .Exact) (hes : f.earth.es ≠ 0)
    (hn : |f.earth.n'| ≤ 1 / 500) (hg : f.geoc = false) (c d : Coord ℝ) (hy : |c.y| ≤ 3 / 2) (hl : |z3_lam f c.x| ≤ 9 / 100)
    (ok : st.forward c = .ok d) : Z4Near st f c d := by
  obtain ⟨v, hk, -, -, hu, hv, -, -, hr⟩ := Frame.from_params_sound params f hf
  have z : ¬ Num.eq (ellipsoid.Ellipsoid.es' (α := ℝ) f.earth) (0.0 : ℝ) := by
    rw [num_eq]; show ¬ f.earth.es = 0.0
    rw [show (0.0 : ℝ) = 0 by norm_num]; exact hes
  unfold build_tmerc at hb
  simp only [ha, bind, Except.bind, pure, Except.pure] at hb
  erw [if_neg z] at hb
  cases hb
  exact z4_classic_tmerc f (by rw [mul_comm]; exact v.ra) hn (ne_of_gt hk) hu hv hr hg c d hy hl ok

/-- `+proj=utm +algo=exact` from the parameters: `lam0` and `y0` are the central meridian and the false northing of the zone. -/
theorem z4_utm (params : Params) (f : Frame ℝ) (st : Step ℝ) (hf : Frame.from_params params = .ok f)
    (hb : build_utm params f = .ok st) (ha : tmerc_algo (α := ℝ) params = .ok .Exact) (hn : |f.earth.n'| ≤ 1 / 500)
    (hg : f.geoc = false) :
    ∃ lam0 y0 : ℝ, st = classic_tmerc { f with lam0 := lam0, phi0 := 0, k0 := 0.9996, x0 := 500000.0, y0 := y0 } ∧
      ∀ c d : Coord ℝ, |c.y| ≤ 3 / 2 → |z3_lam { f with lam0 := lam0 } c.x| ≤ 9 / 100 → st.forward c = .ok d →
        Z4Near st { f with lam0 := lam0 } c d := by
  obtain ⟨v, -, -, -, hu, hv, -, -, hr⟩ := Frame.from_params_sound params f hf
  obtain ⟨lam0, y0, rfl⟩ := projections.FullM.utm_build params f st hb ha
  exact ⟨lam0, y0, rfl, fun c d hy hl ok => z4_classic_tmerc { f with lam0 := lam0, phi0 := 0, k0 := 0.9996, x0 := 500000.0, y0 := y0 }
    (by rw [mul_comm]; exact v.ra) hn (by norm_num) hu hv hr hg c d hy hl ok⟩

/-- `+proj=tmerc` on a sphere, away from the central meridian: latitude, height and time come back exactly, and the longitude under its name in
the turn around the prime meridian. Only the last `1e-12` rad before the edge of that turn are left out. -/
theorem z4_tmerc_sphere (params : Params) (f : Frame ℝ) (st : Step ℝ) (hf : Frame.from_params params = .ok f)
    (hb : build_tmerc params f = .ok st) (hes : f.earth.es = 0) (c d : Coord ℝ)
    (hlon : |angle.adjlon (c.x - f.from_greenwich)| < π - 1.0e-12) (hlat : |c.y| < π / 2)
    (hx : 0.11 ≤ |cos c.y * sin (angle.adjlon (angle.adjlon (c.x - f.from_greenwich) - f.lam0))|) (ok : st.forward c = .ok d) :
    st.inverse d = .ok { c with x := angle.adjlon (c.x - f.from_greenwich) + f.from_greenwich } ∧
      ∃ k : ℤ, angle.adjlon (c.x - f.from_greenwich) + f.from_greenwich = c.x + 2 * π * k := by
  obtain ⟨v, hk, -, -, hu, hv, -⟩ := Frame.from_params_sound params f hf
  have e : st = sphere_tmerc_step f := by
    unfold build_tmerc at hb
    simp only [bind, Except.bind, pure, Except.pure] at hb
    cases ha : tmerc_algo (α := ℝ) params with
    | error e => rw [ha] at hb; cases hb
    | ok algo =>
      have z : Num.eq (ellipsoid.Ellipsoid.es' (α := ℝ) f.earth) (0.0 : ℝ) := by
        rw [num_eq]; show f.earth.es = 0.0; rw [hes]; norm_num
      simp only [ha] at hb
      erw [if_pos z] at hb
      cases hb; rfl
  subst e
  obtain ⟨j, hj⟩ := angle.adjlon_congr (c.x - f.from_greenwich)
  refine ⟨?_, -j, by rw [hj]; push_cast; ring⟩
  have back : ∀ w : ℝ, w + f.from_greenwich - f.from_greenwich = w := fun w => by ring
  refine sphere_tmerc_step_round_trip f { c with x := angle.adjlon (c.x - f.from_greenwich) + f.from_greenwich } d v.a hk hu hv
    (by rw [back]; exact hlon) hlat (by rw [back]; exact hx) ?_
  have same : ∀ s : SphereTmerc ℝ, sphere_tmerc_forward s (angle.adjlon (c.x - f.from_greenwich)) c.y =
      sphere_tmerc_forward s (c.x - f.from_greenwich) c.y := by
    intro s
    unfold sphere_tmerc_forward
    rw [angle.adjlon_idem]
  have key : ∀ c : Coord ℝ, (sphere_tmerc_step f).forward c = NativeProjected.forward
      ⟨f, fun lon lat => sphere_tmerc_forward ⟨f.earth.a, f.k0, f.lam0, f.phi0, f.x0, f.y0⟩ lon lat,
        fun xy => sphere_tmerc_inverse ⟨f.earth.a, f.k0, f.lam0, f.phi0, f.x0, f.y0⟩ xy⟩ c := fun _ => rfl
  rw [key] at ok ⊢
  unfold NativeProjected.forward at ok ⊢
  simp only [num_isNan, num_refuse_infinite_then, Bool.false_eq_true, or_self, ite_false, num_sub, back, latitude_gate_ok c.y hlat.le, bind, Except.bind, same] at ok ⊢
  exact ok

end ProjModel
